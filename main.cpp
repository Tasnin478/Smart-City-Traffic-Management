// =====================================================================
//  Smart City Traffic Management System  -  3D  (OpenGL / FreeGLUT)
//  Single file, no images needed.  Code::Blocks + MSYS2 MinGW64 (or Linux).
//
//  Linker options (Code::Blocks -> Linker settings -> Other linker options):
//        -lfreeglut -lopengl32 -lglu32 -lwinmm -lgdi32
//  Linux:   g++ SmartCity3D_Final.cpp -o city -lglut -lGLU -lGL
//
//  CONTROLS
//    P  pause / resume          N  day / night          W  sunny / rain
//    +  -  traffic speed        A  ACCIDENT + AMBULANCE + POLICE sequence
//    R  reset                   C  auto-camera on/off
//    Arrows / mouse drag = orbit,  Z X / mouse wheel = zoom,  1 2 3 = camera presets
//    ESC exit
//
// =====================================================================

#ifdef _WIN32
#include <windows.h>
#endif
#include <GL/freeglut.h>
#include <GL/glu.h>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <ctime>
#include <vector>
#include <algorithm>

static const float PI = 3.14159265f;
static const float LANE = 3.5f;        // lane centre offset
static const float STOPD = 15.5f;      // stop before zebra crossing; keep vehicle bumpers clear of pedestrians
static const float PED_EDGE = 8.6f;    // pedestrians wait here (on the pavement, just behind the curb)
static const float WORLD = 78.0f;      // vehicles wrap at +-WORLD
static const int   NRAIN = 700;
static const int   NSTAR = 320;

enum { CAR, BUS, TRUCK, BIKE };
enum { M_STAND, M_WALK, M_CRY, M_SHOUT, M_HEAD, M_LYING, M_CARRY, M_PHONE };
enum { ACC_NONE, ACC_PENDING, ACC_RUN };

// ---------------------------------------------------------------------
//  data
// ---------------------------------------------------------------------
struct Veh {
    int type, lane;                 // lane 0 east, 1 west, 2 south, 3 north
    float pos, speed, vmax, len, wid;
    float r, g, b;
    bool braking, actor;
    float pedal;
};
struct Ped { int cw; float lat, t; int dirW, state; bool ready; float anim, spd; int skin; float sh[3]; };
struct Look { float sh[3]; float pa[3]; int skin; bool vest; bool cap = false; };
struct WalkPed { float pos, anim; int axis, side, dir, skin; float sh[3]; };
struct Bys {
    float sx, sz, tx, tz, x, z, yaw; int role; float anim, delay; Look look; bool visible;
};
struct Pt { float x, y, z, vx, vy, vz, life, maxlife; int kind; };   // 0 spark 1 smoke
struct Bld { float x, z, w, d, h, r, g, b; };
struct Bubble { float x, y, z; char txt[48]; int col; };
struct Act { int idx; float p0, d, c1; float ix, iz, iyaw, fx, fz, fyaw; };
struct TL {
    float impact, cry, dispatch, arrive, walk, lift, carry, load, depart, disperse, clear, end, fireOut;
    float polDispatch, polArrive, polOut, polBoard, polDepart;       // police timeline
};

static const int NV = 20;
static Veh veh[NV];
static Ped peds[8];
static WalkPed sidewalkPeds[8];
static Bys bys[6];
static std::vector<Pt> pts;
static std::vector<Bld> blds;
static std::vector<Bubble> bubbles;
static Act act[2];
static TL tl;

static int winW = 1280, winH = 800;
static float simSpeed = 1.0f, realTime = 0.0f;
static bool paused = false, nightMode = false, rainMode = false, autoCam = true;
static float dayLevel = 1.0f, rainAmt = 0.0f;
static int phase = 0; static float phaseT = 0.0f;
static bool pedBlock[2] = { false, false };
static bool trafficJam = false;
static int accidentCount = 0, vehicleCount = NV;

static int accState = ACC_NONE; static float accT = 0, pendT = 0;
static bool camUserOverride = false;

static float camYaw = 18, camPitch = 34, camDist = 52, camTX = 0, camTZ = 0;
static float dYaw = 18, dPitch = 34, dDist = 52, dTX = 0, dTZ = 0;
static float sYaw, sPitch, sDist, sTX, sTZ;
static int lastX = 0, lastY = 0; static bool dragging = false;

static GLUquadric *gQ = NULL;
static double gMV[16], gPR[16]; static GLint gVP[4];
static float rainX[NRAIN], rainY[NRAIN], rainZ[NRAIN];
static float starV[NSTAR][4];
static float eyeX = 0, eyeY = 0, eyeZ = 0;

static const float SKIN[3][3] = { {0.96f,0.78f,0.64f}, {0.80f,0.60f,0.44f}, {0.62f,0.44f,0.32f} };

// ---------------------------------------------------------------------
//  small helpers
// ---------------------------------------------------------------------
static float frand(float a, float b) { return a + (b - a) * (rand() / (float)RAND_MAX); }
static float mixf(float a, float b, float t) { return a + (b - a) * t; }
static float clampf(float v, float lo, float hi) { return v < lo ? lo : (v > hi ? hi : v); }
static float sstep(float t) { t = clampf(t, 0, 1); return t * t * (3 - 2 * t); }
static bool  isNight() { return dayLevel < 0.5f; }
static bool  isRainy() { return rainAmt > 0.5f; }
static void  col(float r, float g, float b) { glColor3f(r, g, b); }

static void box(float x, float y, float z, float sx, float sy, float sz) {
    glPushMatrix(); glTranslatef(x, y, z); glScalef(sx, sy, sz); glutSolidCube(1.0); glPopMatrix();
}
static void ball(float x, float y, float z, float r) {
    glPushMatrix(); glTranslatef(x, y, z); glutSolidSphere(r, 14, 12); glPopMatrix();
}
static void cyl(float x, float y, float z, float r1, float r2, float h) {
    glPushMatrix(); glTranslatef(x, y, z); glRotatef(-90, 1, 0, 0); gluCylinder(gQ, r1, r2, h, 14, 1); glPopMatrix();
}
static void cone(float x, float y, float z, float r, float h) {
    glPushMatrix(); glTranslatef(x, y, z); glRotatef(-90, 1, 0, 0); glutSolidCone(r, h, 16, 2); glPopMatrix();
}
static void glowOn(float r, float g, float b) {
    GLfloat e[4] = { r, g, b, 1 }; glColor3f(r, g, b); glMaterialfv(GL_FRONT_AND_BACK, GL_EMISSION, e);
}
static void glowOff() { GLfloat e[4] = { 0, 0, 0, 1 }; glMaterialfv(GL_FRONT_AND_BACK, GL_EMISSION, e); }
static void flat(float cx, float cz, float sx, float sz, float y) {
    glNormal3f(0, 1, 0);
    glBegin(GL_QUADS);
    glVertex3f(cx - sx / 2, y, cz - sz / 2); glVertex3f(cx - sx / 2, y, cz + sz / 2);
    glVertex3f(cx + sx / 2, y, cz + sz / 2); glVertex3f(cx + sx / 2, y, cz - sz / 2);
    glEnd();
}
static void strut(float x1, float y1, float x2, float y2, float z, float th) {   // bicycle tubes
    float dx = x2 - x1, dy = y2 - y1, L = sqrtf(dx * dx + dy * dy);
    glPushMatrix(); glTranslatef((x1 + x2) / 2, (y1 + y2) / 2, z); glRotatef(atan2f(dy, dx) * 180.0f / PI, 0, 0, 1);
    glScalef(L, th, th); glutSolidCube(1.0); glPopMatrix();
}
// soft additive glow sphere (used for lamps)
static void halo(float x, float y, float z, float r, float cr, float cg, float cb, float a) {
    glDisable(GL_LIGHTING); glEnable(GL_BLEND); glBlendFunc(GL_SRC_ALPHA, GL_ONE); glDepthMask(GL_FALSE);
    glColor4f(cr, cg, cb, a); ball(x, y, z, r);
    glDepthMask(GL_TRUE); glDisable(GL_BLEND); glEnable(GL_LIGHTING);
}

// ---------------------------------------------------------------------
//  lanes / signals
// ---------------------------------------------------------------------
static int   laneDir(int l)  { return (l == 0 || l == 2) ? 1 : -1; }
static int   laneAxis(int l) { return l < 2 ? 0 : 1; }
static float laneOff(int l)  { return (l == 0 || l == 3) ? -LANE : LANE; }
static float laneYaw(int l)  { return l == 0 ? 0.0f : (l == 1 ? 180.0f : (l == 2 ? -90.0f : 90.0f)); }
static void  vehXZ(int lane, float pos, float &x, float &z) {
    if (laneAxis(lane) == 0) { x = pos; z = laneOff(lane); } else { x = laneOff(lane); z = pos; }
}
// 0 red, 1 yellow, 2 green for vehicles on axis (0 = east-west, 1 = north-south)
static bool pedsOnRoad();
static int sigState(int axis) {
    if (accState != ACC_NONE || pedsOnRoad()) return 0;
    if (axis == 0) return phase == 0 ? 2 : (phase == 1 ? 1 : 0);
    return phase == 3 ? 2 : (phase == 4 ? 1 : 0);
}
static bool walkPhase() { return (phase == 2 || phase == 5) && accState == ACC_NONE; }
static float phaseDur(int p) {
    float g = rainMode ? 11.0f : 8.0f;
    if (p == 0 || p == 3) return g;
    if (p == 1 || p == 4) return rainMode ? 4.0f : 2.0f;       // longer YELLOW in rain
    return 7.5f;
}

// ---------------------------------------------------------------------
//  vehicles
// ---------------------------------------------------------------------
static void setType(Veh &v, int t) {
    v.type = t;
    if (t == CAR)        { v.len = 4.4f;  v.wid = 2.0f;  v.vmax = frand(10.0f, 12.5f); }
    else if (t == BUS)   { v.len = 10.0f; v.wid = 2.5f;  v.vmax = frand(8.0f, 9.5f); }
    else if (t == TRUCK) { v.len = 7.5f;  v.wid = 2.4f;  v.vmax = frand(8.0f, 9.5f); }
    else                 { v.len = 1.8f;  v.wid = 0.7f;  v.vmax = frand(5.5f, 6.5f); }
}
static void initVehicles() {
    static const int types[NV] = { CAR, BUS, CAR, TRUCK, CAR,   TRUCK, CAR, BIKE, CAR, BUS,
                                   CAR, BIKE, BUS, CAR, CAR,    BUS, CAR, CAR, TRUCK, BIKE };
    // Keep the front bumper of even the longest bus/truck safely BEFORE the stop line.
    // The old 17-unit spawn put long vehicles inside the junction at startup,
    // so pedestrians could appear among moving traffic.
    static const float D[5] = { 25, 40, 55, 70, 85 };
    static const float pal[8][3] = { {0.95f,0.30f,0.28f}, {0.25f,0.50f,0.95f}, {1.0f,0.82f,0.20f}, {0.30f,0.78f,0.42f},
                                     {0.96f,0.96f,0.98f}, {0.98f,0.55f,0.18f}, {0.65f,0.40f,0.90f}, {0.20f,0.80f,0.85f} };
    for (int i = 0; i < NV; i++) {
        Veh &v = veh[i]; v.lane = i / 5; int dir = laneDir(v.lane);
        setType(v, types[i]);
        v.pos = -dir * D[i % 5]; v.speed = 0.0f; v.braking = false; v.actor = false; v.pedal = frand(0, 6);
        int c = (i * 3 + 1) % 8; v.r = pal[c][0]; v.g = pal[c][1]; v.b = pal[c][2];
        if (v.type == BUS) { v.r = 1.0f; v.g = 0.72f; v.b = 0.15f; }
        if (v.type == TRUCK) { v.r = 0.90f; v.g = 0.45f; v.b = 0.30f; }
    }
}
static float brakeSpeed(float gap, float minGap) {
    if (gap <= minGap) return 0.0f;
    return sqrtf(2.0f * 5.0f * (gap - minGap));
}
// Do not let a vehicle enter the junction while a vehicle from the other
// road is still crossing it. This prevents cars/buses from passing through each other.
static bool vehicleInsideJunction(const Veh &v) {
    // Measure position in the vehicle's direction of travel.
    float along = v.pos * laneDir(v.lane);
    float front = along + v.len * 0.5f;
    float rear  = along - v.len * 0.5f;
    // A vehicle occupies the junction after its front crosses the stop
    // line and until its rear clears the opposite stop line.
    return front > -STOPD + 0.15f && rear < STOPD - 0.15f;
}
static bool crossTrafficInJunction(int lane) {
    int axis = laneAxis(lane);
    for (int j = 0; j < NV; j++) {
        if (veh[j].actor || laneAxis(veh[j].lane) == axis) continue;
        if (vehicleInsideJunction(veh[j])) return true;
    }
    return false;
}
static bool laneFreeAt(int self, int lane, float pos) {
    for (int j = 0; j < NV; j++) if (j != self && veh[j].lane == lane && fabsf(veh[j].pos - pos) < 16.0f) return false;
    return true;
}
static void updateVehicles(float dt) {
    int stopped[4] = { 0, 0, 0, 0 };

    // Update each lane from the front vehicle to the last vehicle.
    // This means every following vehicle sees the leader's new position.
    for (int lane = 0; lane < 4; lane++) {
        int order[NV], count = 0;
        int dir = laneDir(lane);
        int axis = laneAxis(lane);

        for (int i = 0; i < NV; i++) {
            if (veh[i].lane == lane && !veh[i].actor)
                order[count++] = i;
        }

        // Sort by distance along the lane: smallest is at the back.
        for (int i = 0; i < count; i++) {
            for (int j = i + 1; j < count; j++) {
                if (veh[order[i]].pos * dir > veh[order[j]].pos * dir) {
                    int temp = order[i];
                    order[i] = order[j];
                    order[j] = temp;
                }
            }
        }

        // Front-to-back update.
        for (int n = count - 1; n >= 0; n--) {
            Veh &v = veh[order[n]];

            float decel = (rainAmt > 0.5f) ? 4.0f : 5.5f;
            float accel = 2.0f;
            float maxSpeed = v.vmax * (rainAmt > 0.5f ? 0.78f : 1.0f);
            float targetSpeed = maxSpeed;

            // Find the nearest vehicle in front, using its updated position.
            int leader = -1;
            float nearest = 1.0e9f;
            for (int j = 0; j < NV; j++) {
                if (j == order[n] || veh[j].actor || veh[j].lane != lane) continue;
                float ahead = (veh[j].pos - v.pos) * dir;
                if (ahead > 0.0f && ahead < nearest) {
                    nearest = ahead;
                    leader = j;
                }
            }

            float gap = 1.0e9f;
            if (leader >= 0) {
                Veh &frontCar = veh[leader];
                gap = nearest - 0.5f * (v.len + frontCar.len);
                float safeGap = 3.5f + v.speed * 0.35f;

                // Smoothly slow down behind a slower vehicle.
                float followSpeed = sqrtf(frontCar.speed * frontCar.speed +
                    2.0f * decel * fmaxf(0.0f, gap - safeGap));
                targetSpeed = fminf(targetSpeed, followSpeed);
            }

            // Distance from the front bumper to the stop line.
            float along = v.pos * dir;
            float frontAlong = along + v.len * 0.5f;
            float stopDistance = -STOPD - frontAlong;
            bool mustStop = false;

            // Only vehicles that have NOT yet reached the stop line are held back.
            // (Vehicles already past the line keep moving and clear the road, so the
            //  crossing becomes free and pedestrians can walk.)
            if (stopDistance > 0.0f) {
                int light = sigState(axis);

                // Red: stop. Yellow: stop if there is enough braking distance.
                if (light == 0) {
                    mustStop = true;
                } else if (light == 1) {
                    float stoppingDistance = (v.speed * v.speed) / (2.0f * decel);
                    mustStop = stoppingDistance + 2.0f < stopDistance;
                }

                // Do not enter while pedestrians are crossing or an
                // opposing-direction vehicle is still inside the junction.
                if (pedBlock[axis] || accState != ACC_NONE)
                    mustStop = true;

                if (stopDistance < 24.0f && crossTrafficInJunction(lane))
                    mustStop = true;
            }

            if (mustStop) {
                float room = fmaxf(0.0f, stopDistance - 1.3f);
                float signalSpeed = sqrtf(2.0f * decel * room);
                targetSpeed = fminf(targetSpeed, signalSpeed);
            }

            // Acceleration and braking are gradual, never instant.
            float oldSpeed = v.speed;
            if (targetSpeed < v.speed)
                v.speed = fmaxf(targetSpeed, v.speed - decel * dt);
            else
                v.speed = fminf(targetSpeed, v.speed + accel * dt);

            float move = v.speed * dt;

            // Final physical safety limit: never let any same-lane vehicle overlap.
            // Re-check actual bumper coordinates after the leader update.
            float maxMove = move;
            for (int j = 0; j < NV; j++) {
                if (j == order[n] || veh[j].actor || veh[j].lane != lane) continue;
                float ahead = (veh[j].pos - v.pos) * dir;
                if (ahead <= 0.0f) continue;
                float clearGap = ahead - 0.5f * (v.len + veh[j].len);
                float allowed = fmaxf(0.0f, clearGap - 2.5f);
                if (maxMove > allowed) maxMove = allowed;
            }
            if (maxMove < move) {
                move = maxMove;
                v.speed = (dt > 0.0001f) ? move / dt : 0.0f;
            }

            // Stop exactly before the stop line when the light is red.
            if (mustStop && move > fmaxf(0.0f, stopDistance - 1.3f)) {
                move = fmaxf(0.0f, stopDistance - 1.3f);
                v.speed = 0.0f;
            }

            v.pos += dir * move;
            v.pedal += move * 3.0f;
            v.braking = (v.speed < oldSpeed - 0.05f);

            if (v.speed < 0.35f && stopDistance > 0.0f &&
                stopDistance < 40.0f)
                stopped[lane]++;
        }
    }

    // Recycle only after the vehicle has left the visible road and only
    // when there is enough room at the beginning of its lane.
    for (int i = 0; i < NV; i++) {
        Veh &v = veh[i];
        if (v.actor) continue;

        int dir = laneDir(v.lane);
        if (v.pos * dir >= WORLD + 9.5f) {
            float spawnPos = -dir * WORLD;
            if (laneFreeAt(i, v.lane, spawnPos)) {
                v.pos = spawnPos;
                v.speed = 0.0f;
                v.braking = false;
            } else {
                // Hold at the road edge; retry on the next frame.
                v.pos = dir * (WORLD + 9.5f);
                v.speed = 0.0f;
                v.braking = false;
            }
        }
    }

    trafficJam = false;
    for (int lane = 0; lane < 4; lane++) {
        if (stopped[lane] >= 4) trafficJam = true;
    }
}
// ---------------------------------------------------------------------
//  pedestrians at the four zebra crossings
// ---------------------------------------------------------------------
static void pedXZ(const Ped &p, float &x, float &z) {
    if (p.cw == 0)      { x = p.t;          z = -9.0f + p.lat; }
    else if (p.cw == 1) { x = p.t;          z = 9.0f + p.lat; }
    else if (p.cw == 2) { x = -9.0f + p.lat; z = p.t; }
    else                { x = 9.0f + p.lat;  z = p.t; }
}
static float pedYaw(const Ped &p) {
    if (p.cw < 2) return p.dirW > 0 ? 0.0f : 180.0f;
    return p.dirW > 0 ? -90.0f : 90.0f;
}
static bool pedsOnRoad() {
    for (int i = 0; i < 8; i++) if (peds[i].state == 1) return true;
    return false;
}
static void initPeds() {
    static const float shirts[8][3] = { {0.95f,0.45f,0.55f}, {0.30f,0.55f,0.95f}, {0.98f,0.75f,0.25f}, {0.40f,0.80f,0.50f},
                                        {0.75f,0.50f,0.90f}, {0.98f,0.60f,0.30f}, {0.30f,0.80f,0.85f}, {0.90f,0.35f,0.35f} };
    for (int i = 0; i < 8; i++) {
        Ped &p = peds[i]; p.cw = i / 2; p.lat = (i % 2 == 0) ? -0.9f : 0.9f;
        p.t = (i % 2 == 0) ? -PED_EDGE : PED_EDGE; p.dirW = (i % 2 == 0) ? 1 : -1;
        p.state = 0; p.ready = false; p.anim = frand(0, 6); p.spd = 2.9f; p.skin = i % 3;
        for (int k = 0; k < 3; k++) p.sh[k] = shirts[i][k];
    }
}
// Separate pedestrians walk continuously on the sidewalks, not on the road.
static void initSidewalkPeds() {
    static const float shirts[8][3] = {
        {0.90f,0.35f,0.35f},{0.25f,0.55f,0.95f},{0.95f,0.70f,0.20f},{0.25f,0.70f,0.45f},
        {0.75f,0.45f,0.85f},{0.95f,0.55f,0.25f},{0.20f,0.75f,0.80f},{0.85f,0.35f,0.60f}
    };
    for (int i = 0; i < 8; i++) {
        WalkPed &p = sidewalkPeds[i];
        p.axis = i % 2; p.side = (i < 4) ? -1 : 1;
        static const float startPos[4] = { -58.0f, -38.0f, 38.0f, 58.0f };
        p.pos = startPos[i % 4];
        p.dir = (i % 3 == 0) ? -1 : 1; p.anim = frand(0, 6); p.skin = i % 3;
        for (int k = 0; k < 3; k++) p.sh[k] = shirts[i][k];
    }
}
static void updateSidewalkPeds(float dt) {
    for (int i = 0; i < 8; i++) {
        WalkPed &p = sidewalkPeds[i];
        p.pos += p.dir * 1.5f * dt;

        // The centre from -14 to +14 is a road/junction, NOT a sidewalk.
        // Keep each continuous walker on its own outer pavement segment.
        if (p.pos > -14.0f && p.pos < 14.0f) {
            p.pos = (p.dir > 0) ? 14.0f : -14.0f;
            p.dir = -p.dir;
        }
        if (p.pos >= 70.0f) { p.pos = 70.0f; p.dir = -1; }
        if (p.pos <= -70.0f) { p.pos = -70.0f; p.dir = 1; }
        p.anim += dt * 5.0f;
    }
}
static bool junctionClear();

// WALK signal: ON while people are crossing, or when the all-red walk phase is
// running and no vehicle is inside the junction / crossing zone any more.
static bool walkSignalOn() {
    return pedsOnRoad() || (walkPhase() && phaseT > 1.0f && junctionClear());
}

static void updatePeds(float dt) {
    // GATE: pedestrians may start crossing in the all-red walk phase as soon as
    // the junction and the zebra crossings are free of moving vehicles.
    bool gate = walkPhase() && phaseT > 1.0f && junctionClear();
    for (int i = 0; i < 8; i++) {
        Ped &p = peds[i];
        if (p.state == 0) {
            if (gate && p.ready) {
                p.state = 1;
                p.ready = false;
                p.dirW = (p.t < 0.0f) ? 1 : -1;
            }
        } else {
            float sp = (accState != ACC_NONE) ? 4.2f : p.spd;       // hurry if an accident starts
            p.t += p.dirW * sp * dt;
            p.anim += dt * 7.5f;
            if (p.dirW * p.t >= PED_EDGE) {
                p.t = p.dirW * PED_EDGE;
                p.state = 0;
            }
        }
    }
    // Traffic stays stopped for as long as anybody is on a crossing.
    pedBlock[0] = pedBlock[1] = pedsOnRoad();
}

// ---------------------------------------------------------------------
//  accident timeline
// ---------------------------------------------------------------------
static void buildTimeline(float imp) {
    tl.impact = imp; tl.cry = imp + 0.5f; tl.dispatch = imp + 2.0f; tl.arrive = tl.dispatch + 6.0f;
    tl.walk = tl.arrive + 1.0f; tl.lift = tl.walk + 2.5f; tl.carry = tl.lift + 1.8f; tl.load = tl.carry + 4.6f;
    tl.depart = tl.load + 2.0f; tl.disperse = tl.depart + 2.0f; tl.clear = tl.disperse + 6.0f;
    tl.fireOut = tl.arrive + 2.0f;
    // police: called a little after the crash, arrives shortly after the ambulance,
    // officers secure the scene and leave when the wreck is cleared
    tl.polDispatch = imp + 3.0f; tl.polArrive = tl.polDispatch + 7.0f; tl.polOut = tl.polArrive + 0.8f;
    tl.polBoard = tl.disperse + 1.5f; tl.polDepart = tl.clear;
    tl.end = tl.clear + 3.5f;
}
static const float PAT_X = -1.4f, PAT_Z = -1.8f;       // injured person
static const float AMB_Z = 0.9f, AMB_STOP = -4.5f;
static const float POL_Z = -0.9f, POL_STOP = 14.5f;    // police car lane / parking spot (coming from the east)

static bool ambPose(float T, float &x, float &z) {
    z = AMB_Z; x = -200.0f;
    if (T < tl.dispatch) return false;
    if (T < tl.arrive) { float s = (T - tl.dispatch) / (tl.arrive - tl.dispatch); x = -95.0f + (95.0f + AMB_STOP) * (1 - powf(1 - s, 1.6f)); return true; }
    if (T < tl.depart) { x = AMB_STOP; return true; }
    float tau = T - tl.depart; x = AMB_STOP + 2.0f * tau * tau; return x < 100.0f;
}
static bool policePose(float T, float &x, float &z) {
    z = POL_Z; x = 200.0f;
    if (T < tl.polDispatch) return false;
    if (T < tl.polArrive) { float s = (T - tl.polDispatch) / (tl.polArrive - tl.polDispatch); x = 95.0f - (95.0f - POL_STOP) * (1 - powf(1 - s, 1.6f)); return true; }
    if (T < tl.polDepart) { x = POL_STOP; return true; }
    float tau = T - tl.polDepart; x = POL_STOP - 3.2f * tau * tau; return x > -100.0f;
}

// ---- synthesized audio (Windows) ------------------------------------
static std::vector<short> gAudio;
static const int SR = 22050;
static float sirenAmp(float t) {
    if (t < tl.dispatch) return 0;
    if (t < tl.arrive) { float s = (t - tl.dispatch) / (tl.arrive - tl.dispatch); return 0.03f + 0.30f * s * s; }
    if (t < tl.depart) return 0.30f;
    float k = (t - tl.depart) / 8.0f; return k < 1 ? 0.30f * (1 - k) : 0.0f;
}
// police siren: loud while approaching, switched off shortly after arrival, quiet yelp when leaving
static float polSirenAmp(float t) {
    if (t < tl.polDispatch) return 0;
    if (t < tl.polArrive) { float s = (t - tl.polDispatch) / (tl.polArrive - tl.polDispatch); return 0.03f + 0.22f * s * s; }
    if (t < tl.polArrive + 2.0f) { float k = (t - tl.polArrive) / 2.0f; return 0.25f * (1 - k); }
    if (t < tl.polDepart) return 0.0f;
    float k = (t - tl.polDepart) / 5.0f; return k < 1 ? 0.20f * (1 - k) : 0.0f;
}
static void renderAudio() {
    int N = (int)((tl.polDepart + 5.0f) * SR);
    std::vector<float> m(N, 0.0f);
    unsigned int seed = 12345;
    // crash : noise burst + low thump + metal ring + glass
    int i0 = (int)(tl.impact * SR);
    for (int i = i0; i < N && i < i0 + (int)(1.2f * SR); i++) {
        float n = (i - i0) / (float)SR; seed = seed * 1664525u + 1013904223u;
        float noise = ((seed >> 8) & 0xFFFF) / 32768.0f - 1.0f;
        m[i] += exp(-n * 5.0f) * (0.55f * noise + 0.5f * sinf(2 * PI * 62.0f * n)) * 0.9f;
        m[i] += sinf(2 * PI * (950.0f - 500.0f * n) * n) * exp(-n * 8.0f) * 0.25f;
        if (n > 0.28f) { float g = n - 0.28f; m[i] += noise * exp(-g * 14.0f) * 0.25f * sinf(2 * PI * 3100.0f * g); }
    }
    // ---- CRYING (synthetic, sob-like): gasp -> falling wail with vibrato + sob pulsing -> breath gap
    // 3 different voices, formant-shaped harmonics so it sounds like a human wail, not a plain beep.
    // The crying stops when the crowd disperses.
    {
        const float base[3] = { 430.0f, 560.0f, 350.0f }, vs[3] = { 0.3f, 1.0f, 1.8f };
        for (int v = 0; v < 3; v++) {
            float ph = 0;
            int a = (int)((tl.impact + vs[v]) * SR), b = (int)(tl.disperse * SR);
            float total = (tl.disperse - tl.impact - vs[v]);
            float cyc = 2.0f + 0.3f * v;
            for (int i = a; i < N && i < b; i++) {
                float t = (i - a) / (float)SR, u = fmodf(t, cyc);
                float gl = clampf(t / 1.0f, 0.0f, 1.0f) * clampf((total - t) / 1.5f, 0.0f, 1.0f);   // fade in / out
                seed = seed * 1664525u + 1013904223u;
                float noise = ((seed >> 8) & 0xFFFF) / 32768.0f - 1.0f;
                float s = 0.0f;
                if (u < 0.25f) {                                        // sharp sobbing inhale (gasp)
                    float e = sinf(PI * u / 0.25f);
                    s = noise * e * 0.06f;
                } else if (u < cyc - 0.35f) {                            // wail
                    float w = (u - 0.25f) / (cyc - 0.60f);
                    float env = powf(sinf(PI * clampf(w, 0.0f, 1.0f)), 0.7f) * 0.12f;
                    float trem = 0.65f + 0.35f * sinf(2 * PI * 7.5f * t);                // sob pulsing
                    float f = base[v] * (1.28f - 0.38f * w) + 14.0f * sinf(2 * PI * 5.5f * t);   // falling pitch + vibrato
                    ph += 2 * PI * f / SR; if (ph > 2 * PI) ph -= 2 * PI;
                    float h = 0.0f;
                    for (int k = 1; k <= 8; k++) {
                        float fk = f * k;
                        float d1 = (fk - 900.0f) / 450.0f, d2 = (fk - 2500.0f) / 800.0f;
                        float amp = expf(-d1 * d1) + 0.6f * expf(-d2 * d2) + 0.15f / k;
                        h += amp * sinf(k * ph);
                    }
                    s = (h * 0.5f * trem + noise * 0.15f) * env;
                }                                                        // else: short silent breath
                m[i] += s * gl;
            }
        }
    }
    // ambulance siren
    float ph = 0;
    for (int i = (int)(tl.dispatch * SR); i < N; i++) {
        float t = i / (float)SR, a = sirenAmp(t); if (a <= 0) continue;
        float f = 700.0f + 400.0f * (0.5f - 0.5f * cosf(2 * PI * t / 1.5f));
        ph += 2 * PI * f / SR; if (ph > 2 * PI) ph -= 2 * PI;
        m[i] += (sinf(ph) + 0.35f * sinf(2 * ph)) * a;
    }
    // police siren (faster, higher "yelp" so it sounds different from the ambulance)
    float pph = 0;
    for (int i = (int)(tl.polDispatch * SR); i < N; i++) {
        float t = i / (float)SR, a = polSirenAmp(t); if (a <= 0) continue;
        float f = 750.0f + 550.0f * fabsf(sinf(PI * t * 2.2f));
        pph += 2 * PI * f / SR; if (pph > 2 * PI) pph -= 2 * PI;
        m[i] += (sinf(pph) + 0.5f * sinf(3 * pph) * 0.6f + 0.25f * sinf(2 * pph)) * a * 0.8f;
    }
    gAudio.assign(N, 0);
    for (int i = 0; i < N; i++) gAudio[i] = (short)(clampf(m[i], -1.0f, 1.0f) * 26000.0f);
}

// ---- spoken lines (time-based dialogue) --------------------------------
// FIX: the old code kept repeating "call the ambulance" lines until the whole
// accident ended, so people still shouted for the ambulance AFTER it had arrived
// and even after it left. Now every line is scheduled at a fixed moment of the
// timeline: calling lines only BEFORE the ambulance arrives, relief / worry lines
// after it arrives, and nothing is said about calling it once it has left.
static int gSpoken = 0;              // how many lines were spoken (for testing)
struct Speech { float t; const char *txt; };
static Speech sched[16];
static int schedN = 0, schedIdx = 0;
static void addSpeech(float t, const char *s) { if (schedN < 16) { sched[schedN].t = t; sched[schedN].txt = s; schedN++; } }
static void buildSchedule() {
    schedN = 0; schedIdx = 0;
    // before the ambulance reaches the scene
    addSpeech(tl.cry,              "Oh my God! Call the ambulance!");
    addSpeech(tl.cry + 3.3f,       "Please hurry. Call an ambulance!");
    addSpeech(tl.dispatch + 4.8f,  "I can hear the siren. They are coming!");
    // the ambulance is here: no more "call the ambulance"
    addSpeech(tl.arrive + 1.5f,    "Thank God! The ambulance is here!");
    addSpeech(tl.lift + 0.5f,      "Please save him!");
    // police on the scene
    addSpeech(tl.polArrive + 4.5f, "Everyone please stay back. Police are here.");
    // patient is being loaded
    addSpeech(tl.load + 0.2f,      "Please take him to the hospital quickly!");
}

#ifdef _WIN32
static std::vector<unsigned char> gPlayBuf;
static void audioStop() { PlaySoundA(NULL, NULL, 0); }
static void audioStart(float fromT) {
    if (gAudio.empty()) return;
    int off = (int)(fromT * SR); if (off < 0) off = 0; if (off >= (int)gAudio.size()) return;
    unsigned int dataBytes = (unsigned int)((gAudio.size() - off) * 2), riff = 36 + dataBytes;
    gPlayBuf.assign(44 + dataBytes, 0);
    unsigned char *h = &gPlayBuf[0]; unsigned int sr = SR, br = SR * 2, fl = 16; unsigned short pcm = 1, ch = 1, ba = 2, bits = 16;
    memcpy(h, "RIFF", 4); memcpy(h + 4, &riff, 4); memcpy(h + 8, "WAVEfmt ", 8); memcpy(h + 16, &fl, 4);
    memcpy(h + 20, &pcm, 2); memcpy(h + 22, &ch, 2); memcpy(h + 24, &sr, 4); memcpy(h + 28, &br, 4);
    memcpy(h + 32, &ba, 2); memcpy(h + 34, &bits, 2); memcpy(h + 36, "data", 4); memcpy(h + 40, &dataBytes, 4);
    memcpy(h + 44, &gAudio[off], dataBytes);
    PlaySoundA((LPCSTR)&gPlayBuf[0], NULL, SND_MEMORY | SND_ASYNC);
}
static void audioStartAccident() {
    audioStart(0.0f);
}

// Speak one short line with the Windows built-in speech voice (no extra file needed).
static void speakText(const char *line) {
    gSpoken++;
    char cmd[700];
    sprintf(cmd,
        "powershell.exe -NoProfile -WindowStyle Hidden -Command \"Add-Type -AssemblyName System.Speech; $v=New-Object System.Speech.Synthesis.SpeechSynthesizer; $v.Rate=0; $v.Volume=100; $v.Speak('%s'); $v.Dispose()\"",
        line);
    STARTUPINFOA si; PROCESS_INFORMATION pi;
    ZeroMemory(&si, sizeof(si)); ZeroMemory(&pi, sizeof(pi)); si.cb = sizeof(si);
    if (CreateProcessA(NULL, cmd, NULL, NULL, FALSE, CREATE_NO_WINDOW, NULL, NULL, &si, &pi)) {
        CloseHandle(pi.hThread);
        CloseHandle(pi.hProcess);
    }
}
#else
static void audioStop() {}
static void audioStart(float) {}
static void audioStartAccident() {}
static void speakText(const char *) { gSpoken++; }
#endif
static void speakAccidentLine(float t) {
    while (schedIdx < schedN && t >= sched[schedIdx].t) {
        speakText(sched[schedIdx].txt);
        schedIdx++;
    }
}

// ---- accident control -------------------------------------------------
static int pickLead(int lane) {      // vehicle of this lane nearest to its stop line (still before it)
    int dir = laneDir(lane), best = -1; float bd = 1e9f;
    for (int i = 0; i < NV; i++) {
        if (veh[i].lane != lane) continue;
        float front = veh[i].pos + dir * veh[i].len / 2, d = -STOPD - front * dir;
        if (d > -0.5f && d < bd) { bd = d; best = i; }
    }
    if (best >= 0) return best;
    float bp = 1e9f;                                             // none left before the line: recycle the last one
    for (int i = 0; i < NV; i++) if (veh[i].lane == lane && veh[i].pos * dir < bp) { bp = veh[i].pos * dir; best = i; }
    veh[best].pos = -dir * 45.0f; veh[best].speed = 0;
    return best;
}
// only the real crossing area matters (the old 10.8 limit could deadlock the accident)
static bool junctionClear() {
    for (int i = 0; i < NV; i++) {
        const Veh &v = veh[i];
        if (vehicleInsideJunction(v)) return false;
    }
    return true;
}
// emergency: if the junction never clears, push the blocking vehicles away
static void forceClearJunction() {
    for (int i = 0; i < NV; i++) {
        Veh &v = veh[i]; int dir = laneDir(v.lane);
        if (v.pos - v.len / 2 < 10.8f && v.pos + v.len / 2 > -10.8f) {
            v.pos = -dir * (WORLD + 14.0f); v.speed = 0; v.braking = false;
        }
    }
    for (int i = 0; i < 8; i++) if (peds[i].state == 1) { peds[i].t = peds[i].dirW * PED_EDGE; peds[i].state = 0; }
}
static void spawnSparks(float x, float y, float z, int n) {
    for (int i = 0; i < n; i++) {
        Pt p; p.x = x; p.y = y; p.z = z; p.vx = frand(-6, 6); p.vy = frand(1, 7); p.vz = frand(-6, 6);
        p.life = p.maxlife = frand(0.4f, 0.9f); p.kind = 0; pts.push_back(p);
    }
}
static void bysSetup() {
    static const float sp[6][4] = { {-10.5f,-10.5f, -1.2f,-5.9f}, {-11.0f,10.5f, -2.5f,-3.3f}, {10.5f,-10.8f, 2.6f,-7.0f},
                                    { 7.8f,-3.2f, 7.6f,-2.0f},    {10.8f,11.0f, 7.4f,-0.9f},  {-14.0f,-9.5f, -3.4f,-4.9f} };
    static const int roles[6] = { M_CRY, M_CRY, M_SHOUT, M_HEAD, M_PHONE, M_CRY };
    static const float shirts[6][3] = { {0.95f,0.40f,0.55f}, {0.35f,0.60f,0.95f}, {0.98f,0.78f,0.25f}, {0.50f,0.80f,0.45f}, {0.85f,0.50f,0.90f}, {0.98f,0.60f,0.35f} };
    for (int i = 0; i < 6; i++) {
        Bys &b = bys[i]; b.sx = sp[i][0]; b.sz = sp[i][1]; b.tx = sp[i][2]; b.tz = sp[i][3]; b.x = b.sx; b.z = b.sz;
        b.role = roles[i]; b.anim = frand(0, 6); b.delay = 0.1f * i; b.yaw = 0; b.visible = (i != 3);
        for (int k = 0; k < 3; k++) { b.look.sh[k] = shirts[i][k]; }
        b.look.pa[0] = 0.18f; b.look.pa[1] = 0.20f; b.look.pa[2] = 0.35f; b.look.skin = i % 3; b.look.vest = false;
    }
}
static void startAccident() {
    if (accState != ACC_NONE) return;
    accState = ACC_PENDING; pendT = 0;
    sYaw = dYaw; sPitch = dPitch; sDist = dDist; sTX = dTX; sTZ = dTZ; camUserOverride = false;
    if (autoCam) { dYaw = 18; dPitch = 48; dDist = 25; dTX = 2.0f; dTZ = -3.8f; }
}
static void launchActors() {
    int a = pickLead(0), b = pickLead(2);
    veh[a].type = CAR; veh[a].len = 4.4f; veh[a].wid = 2.0f; veh[a].actor = true;
    veh[b].type = CAR; veh[b].len = 4.4f; veh[b].wid = 2.0f; veh[b].actor = true;
    veh[a].r = 0.95f; veh[a].g = 0.25f; veh[a].b = 0.22f; veh[b].r = 0.25f; veh[b].g = 0.50f; veh[b].b = 0.95f;
    act[0].idx = a; act[1].idx = b;
    act[0].p0 = veh[a].pos; act[0].d = 1.7f - veh[a].pos;
    act[1].p0 = veh[b].pos; act[1].d = -6.2f - veh[b].pos;
    float T = clampf(fmaxf(act[0].d, act[1].d) / 11.0f, 2.6f, 4.5f);
    act[0].c1 = clampf(veh[a].speed * T / act[0].d, 0.4f, 1.6f);
    act[1].c1 = clampf(veh[b].speed * T / act[1].d, 0.4f, 1.6f);
    act[0].ix = 1.7f; act[0].iz = -3.5f; act[0].iyaw = 0;   act[0].fx = 2.6f; act[0].fz = -3.0f; act[0].fyaw = -35.0f;
    act[1].ix = 3.5f; act[1].iz = -6.2f; act[1].iyaw = -90; act[1].fx = 7.0f; act[1].fz = -5.4f; act[1].fyaw = -55.0f;
    buildTimeline(T); renderAudio(); bysSetup();
    buildSchedule();                                      // dialogue schedule restarts in every accident
    accState = ACC_RUN; accT = 0; accidentCount++;
    audioStartAccident();
}
static void endAccident() {
    for (int k = 0; k < 2; k++) {
        Veh &v = veh[act[k].idx]; int dir = laneDir(v.lane);
        v.actor = false; v.speed = 0; v.pos = -dir * (WORLD + 14.0f); v.braking = false;
    }
    accState = ACC_NONE; phase = 0; phaseT = 0; pts.clear(); audioStop();
    schedN = 0; schedIdx = 0;
    dYaw = sYaw; dPitch = sPitch; dDist = sDist; dTX = sTX; dTZ = sTZ;
    for (int i = 0; i < 6; i++) { bys[i].x = bys[i].sx; bys[i].z = bys[i].sz; }
}
static void actorPose(int k, float &x, float &z, float &yaw, float &dmg) {
    const Act &a = act[k]; const Veh &v = veh[a.idx];
    if (accT < tl.impact) {
        float u = accT / tl.impact, e = a.c1 * u + (1 - a.c1) * u * u;
        vehXZ(v.lane, a.p0 + a.d * e, x, z); yaw = laneYaw(v.lane); dmg = 0;
    } else {
        float s = sstep((accT - tl.impact) / 1.2f);
        x = mixf(a.ix, a.fx, s); z = mixf(a.iz, a.fz, s); yaw = mixf(a.iyaw, a.fyaw, s); dmg = s;
    }
}

// ---- bystanders / paramedics / police ----------------------------------
static void updateBystanders(float dt) {
    for (int i = 0; i < 6; i++) {
        Bys &b = bys[i]; b.anim += dt * 6.0f;
        if (accState != ACC_RUN) { b.x = b.sx; b.z = b.sz; continue; }
        if (i == 3) b.visible = (accT > tl.impact + 0.8f && accT < tl.clear);
        float dx, dz, sp; bool toTarget = accT >= tl.impact + b.delay && accT < tl.disperse;
        if (i == 3 && !b.visible) continue;
        if (accT < tl.impact + b.delay) continue;
        if (toTarget) { dx = b.tx - b.x; dz = b.tz - b.z; sp = 3.8f; } else { dx = b.sx - b.x; dz = b.sz - b.z; sp = 2.4f; }
        float d = sqrtf(dx * dx + dz * dz);
        if (d > 0.12f) {
            float s = fminf(d, sp * dt); b.x += dx / d * s; b.z += dz / d * s;
            b.yaw = atan2f(-dz, dx) * 180.0f / PI;
        } else if (toTarget) {
            float cx = 3.0f - b.x, cz = -3.5f - b.z; b.yaw = atan2f(-cz, cx) * 180.0f / PI;
        }
    }
}
static bool bysWalking(int i) {
    const Bys &b = bys[i]; if (accState != ACC_RUN || accT < tl.impact + b.delay) return false;
    float tx = (accT < tl.disperse) ? b.tx : b.sx, tz = (accT < tl.disperse) ? b.tz : b.sz;
    return sqrtf((tx - b.x) * (tx - b.x) + (tz - b.z) * (tz - b.z)) > 0.15f;
}
struct Team { bool vis, moving, onStr, patVis; float x, z, yaw, strY; };
static Team teamPose(float T) {
    Team t; t.vis = false; t.moving = false; t.onStr = false; t.patVis = false; t.x = t.z = 0; t.yaw = 0; t.strY = 0.85f;
    if (T < tl.walk) { t.patVis = true; return t; }
    if (T < tl.lift) {
        float u = sstep((T - tl.walk) / (tl.lift - tl.walk));
        t.vis = true; t.patVis = true; t.moving = u < 0.98f; t.x = mixf(-4.0f, PAT_X, u); t.z = mixf(-1.15f, PAT_Z, u); t.yaw = 0; return t;
    }
    if (T < tl.carry) {
        float u = (T - tl.lift) / (tl.carry - tl.lift);
        t.vis = true; t.patVis = true; t.x = PAT_X; t.z = PAT_Z; t.yaw = 180;
        t.strY = u < 0.5f ? mixf(0.85f, 0.25f, u * 2) : mixf(0.25f, 0.85f, (u - 0.5f) * 2); t.onStr = u >= 0.5f; return t;
    }
    if (T < tl.load) {
        float u = (T - tl.carry) / (tl.load - tl.carry);
        float L1 = fabsf(-10.6f - PAT_X), L2 = 1.5f + 0.9f + 0.3f, tot = L1 + L2, d = u * tot;
        t.vis = true; t.patVis = true; t.moving = true; t.onStr = true; t.yaw = 180;
        if (d < L1) { float k = d / L1; t.x = mixf(PAT_X, -10.6f, k); t.z = mixf(PAT_Z, -1.4f, k); }
        else { float k = (d - L1) / L2; t.x = -10.6f; t.z = mixf(-1.4f, AMB_Z, k); }
        return t;
    }
    if (T < tl.depart) {
        float u = (T - tl.load) / (tl.depart - tl.load);
        t.x = mixf(-10.6f, -8.3f, sstep(u)); t.z = AMB_Z; t.yaw = 0; t.onStr = true;
        t.vis = u < 0.75f; t.patVis = u < 0.75f; t.moving = u < 0.9f; return t;
    }
    return t;
}
// two police officers: get out of the patrol car, walk to the scene, stay there, then walk back and leave
struct Officer { bool vis, moving; float x, z, yaw; };
static Officer officerPose(int k, float T) {
    static const float TX[2] = { 5.6f, 10.0f }, TZ[2] = { -0.4f, -2.7f };
    Officer o; o.vis = false; o.moving = false; o.x = o.z = o.yaw = 0;
    float dX = POL_STOP + (k == 0 ? -1.0f : 1.0f), dZ = -2.4f;           // car door positions
    float t0 = tl.polOut + 0.6f * k, t1 = tl.polBoard + 0.5f * k;
    if (T < t0) return o;
    float fx, fz, tx, tz, u;
    if (T < t0 + 3.2f) { fx = dX; fz = dZ; tx = TX[k]; tz = TZ[k]; u = (T - t0) / 3.2f; }
    else if (T < t1) {                                                  // standing at the scene, facing the wreck
        o.vis = true; o.x = TX[k]; o.z = TZ[k];
        o.yaw = atan2f(-(-4.0f - o.z), 3.0f - o.x) * 180.0f / PI; return o;
    }
    else if (T < t1 + 3.0f) { fx = TX[k]; fz = TZ[k]; tx = dX; tz = dZ; u = (T - t1) / 3.0f; }
    else return o;
    u = sstep(u);
    o.vis = true; o.moving = (u > 0.02f && u < 0.98f);
    o.x = mixf(fx, tx, u); o.z = mixf(fz, tz, u);
    o.yaw = atan2f(-(tz - fz), tx - fx) * 180.0f / PI;
    return o;
}

// ---------------------------------------------------------------------
//  update
// ---------------------------------------------------------------------
static void resetSim() {
    initVehicles(); initPeds(); initSidewalkPeds(); bysSetup(); pts.clear();
    accState = ACC_NONE; accT = 0; phase = 0; phaseT = 0; accidentCount = 0; paused = false; audioStop();
    schedN = 0; schedIdx = 0;
    dYaw = 18; dPitch = 34; dDist = 52; dTX = 0; dTZ = 0;
}
static void stepSim(float rdt) {
    realTime += rdt;
    dayLevel += ((nightMode ? 0.0f : 1.0f) - dayLevel) * fminf(1.0f, rdt * 1.6f);
    rainAmt  += ((rainMode ? 1.0f : 0.0f) - rainAmt)  * fminf(1.0f, rdt * 1.6f);
    if (rainAmt > 0.02f) for (int i = 0; i < NRAIN; i++) { rainY[i] -= 45.0f * rdt; if (rainY[i] < 0) rainY[i] += 40.0f; }

    float k = fminf(1.0f, rdt * 4.0f);                       // smooth camera
    camYaw += (dYaw - camYaw) * k; camPitch += (dPitch - camPitch) * k; camDist += (dDist - camDist) * k;
    camTX += (dTX - camTX) * k; camTZ += (dTZ - camTZ) * k;

    if (paused) return;
    float dt = rdt * simSpeed;
    updateSidewalkPeds(dt);
    if (accState == ACC_NONE) {
        phaseT += dt;
        if (phaseT >= phaseDur(phase)) {
            // The all-red WALK phase is held until every waiting pedestrian has
            // really crossed. (A 10 s safety limit prevents any deadlock.)
            bool walkPh = (phase == 2 || phase == 5), waiting = false;
            for (int i = 0; i < 8; i++) if (peds[i].ready && peds[i].state == 0) waiting = true;
            bool hold = walkPh && (pedsOnRoad() || (waiting && phaseT < phaseDur(phase) + 10.0f));
            if (!hold) {
                phaseT = 0;
                phase = (phase + 1) % 6;
                for (int i = 0; i < 8; i++) peds[i].ready = (phase == 2 || phase == 5);
            }
        }
    }
    updatePeds(dt);
    updateVehicles(dt);

    if (accState == ACC_PENDING) {
        pendT += rdt;
        bool ok = pendT > 0.6f && !pedsOnRoad() && junctionClear();
        if (!ok && pendT > 7.0f) { forceClearJunction(); ok = true; }     // never get stuck waiting
        if (ok) launchActors();
    } else if (accState == ACC_RUN) {
        float prev = accT; accT += rdt;
        speakAccidentLine(accT);
        if (prev < tl.impact && accT >= tl.impact) { spawnSparks(3.2f, 0.9f, -3.8f, 70); }
        if (accT >= tl.impact && accT < tl.clear) {
            static float emit = 0; emit += rdt * 16.0f;
            while (emit > 1.0f) {
                emit -= 1.0f;
                for (int c = 0; c < 2; c++) {
                    float x, z, yaw, dm; actorPose(c, x, z, yaw, dm);
                    float fxv = cosf(yaw * PI / 180.0f) * 1.6f, fzv = -sinf(yaw * PI / 180.0f) * 1.6f;
                    Pt p; p.x = x + fxv; p.y = 1.3f; p.z = z + fzv; p.vx = frand(-0.3f, 0.3f); p.vy = frand(1.0f, 1.8f);
                    p.vz = frand(-0.3f, 0.3f); p.life = p.maxlife = frand(2.0f, 3.4f); p.kind = 1; pts.push_back(p);
                }
            }
        }
        // auto camera keeps a close view of the accident
        if (autoCam && !camUserOverride) {
            dTX = 2.0f;
            dTZ = -3.8f;
            dYaw = 18;
            dPitch = 48;
            dDist = 25;
        }
        updateBystanders(rdt);
        if (accT >= tl.end) endAccident();
    }
    for (size_t i = 0; i < pts.size(); i++) {
        Pt &p = pts[i]; p.life -= rdt; p.x += p.vx * rdt; p.y += p.vy * rdt; p.z += p.vz * rdt;
        if (p.kind == 0) { p.vy -= 14.0f * rdt; if (p.y < 0.05f) { p.y = 0.05f; p.vy *= -0.3f; } }
    }
    pts.erase(std::remove_if(pts.begin(), pts.end(), [](const Pt &p) { return p.life <= 0; }), pts.end());
}

// ---------------------------------------------------------------------
//  scenery
// ---------------------------------------------------------------------
static void initCity() {
    blds.clear();
    static const float pal[7][3] = { {0.98f,0.92f,0.78f}, {0.98f,0.80f,0.68f}, {0.74f,0.86f,0.97f}, {0.77f,0.94f,0.84f},
                                     {0.85f,0.80f,0.96f}, {0.99f,0.96f,0.72f}, {0.96f,0.78f,0.82f} };
    static const float spec[4][5] = { {17,17,10,10,0}, {34,16.5f,12,9,0}, {16.5f,34,9,12,0}, {37,37,14,12,0} };
    static const float hts[4][4] = { {16,11,13,24}, {22,14,10,18}, {12,20,15,26}, {18,12,22,14} };
    int q = 0;
    for (int sx = -1; sx <= 1; sx += 2) for (int sz = -1; sz <= 1; sz += 2) {
        for (int k = 0; k < 4; k++) {
            Bld b; b.x = sx * spec[k][0]; b.z = sz * spec[k][1]; b.w = spec[k][2]; b.d = spec[k][3]; b.h = hts[q][k];
            int c = (q * 4 + k * 3) % 7; b.r = pal[c][0]; b.g = pal[c][1]; b.b = pal[c][2]; blds.push_back(b);
        }
        q++;
    }
}
static void drawGround() {
    col(0.42f, 0.74f, 0.34f); flat(0, 0, 400, 400, -0.05f);                        // grass
    float w0 = mixf(0.50f, 0.30f, rainAmt);                                        // wet road is darker
    col(w0, w0 + 0.01f, w0 + 0.05f); flat(0, 0, 2 * (WORLD + 14), 14, 0.0f); flat(0, 0, 14, 2 * (WORLD + 14), 0.0f);   // roads
    float p0 = mixf(0.74f, 0.55f, rainAmt);
    col(p0, p0 - 0.02f, p0 - 0.08f);                                               // pavements
    for (int sx = -1; sx <= 1; sx += 2) for (int sz = -1; sz <= 1; sz += 2) {
        float w = WORLD + 14 - 7, cx = sx * (7 + w / 2), cz = sz * (7 + w / 2);
        box(cx, 0.09f, cz, w, 0.18f, w);
    }
    col(0.90f, 0.88f, 0.82f);                                                      // curbs
    for (int s = -1; s <= 1; s += 2) for (int e = -1; e <= 1; e += 2) {
        box(s * (7 + (WORLD + 7) / 2), 0.2f, e * 7.0f, WORLD + 7, 0.05f, 0.18f);
        box(e * 7.0f, 0.2f, s * (7 + (WORLD + 7) / 2), 0.18f, 0.05f, WORLD + 7);
    }
}
static void drawMarkings() {
    col(1.0f, 0.86f, 0.15f);                                                       // centre dashes
    for (int s = -1; s <= 1; s += 2) for (float a = 13; a < WORLD + 10; a += 6) {
        flat(s * (a + 1.5f), 0, 3.0f, 0.22f, 0.03f); flat(0, s * (a + 1.5f), 0.22f, 3.0f, 0.03f);
    }
    col(0.98f, 0.98f, 0.98f);                                                      // edge lines
    for (int s = -1; s <= 1; s += 2) for (int e = -1; e <= 1; e += 2) {
        flat(s * (10.5f + (WORLD + 3.5f - 10.5f) / 2), e * 6.7f, WORLD + 3.5f - 10.5f, 0.15f, 0.03f);
        flat(e * 6.7f, s * (10.5f + (WORLD + 3.5f - 10.5f) / 2), 0.15f, WORLD + 3.5f - 10.5f, 0.03f);
    }
    for (int s = -1; s <= 1; s += 2) for (float p = -5.6f; p <= 5.7f; p += 1.4f) {    // zebra crossings
        flat(p, s * 9.0f, 0.75f, 3.0f, 0.035f); flat(s * 9.0f, p, 3.0f, 0.75f, 0.035f);
    }
    for (int l = 0; l < 4; l++) {                                                  // stop lines
        float x, z; vehXZ(l, -laneDir(l) * (STOPD - 0.3f), x, z);
        if (laneAxis(l) == 0) flat(x, z, 0.4f, 6.4f, 0.035f); else flat(x, z, 6.4f, 0.4f, 0.035f);
    }
}
static void winColor(bool night, int h) {
    if (night) { if (h % 4 != 0) col(1.0f, 0.88f, 0.45f); else col(0.30f, 0.38f, 0.50f); }
    else col(0.50f, 0.76f, 0.92f);
}
static void drawBuildings() {
    bool night = isNight();
    for (size_t i = 0; i < blds.size(); i++) {
        const Bld &b = blds[i];
        col(b.r, b.g, b.b);            box(b.x, 0.18f + b.h / 2, b.z, b.w, b.h, b.d);
        col(b.r * 0.78f, b.g * 0.78f, b.b * 0.78f); box(b.x, 0.18f + b.h + 0.2f, b.z, b.w + 0.5f, 0.4f, b.d + 0.5f);
        col(0.85f, 0.85f, 0.88f);      box(b.x + b.w * 0.2f, 0.18f + b.h + 0.9f, b.z - b.d * 0.15f, b.w * 0.28f, 1.0f, b.d * 0.25f);
        float zs = (b.z < 0) ? 1.0f : -1.0f, xs = (b.x < 0) ? 1.0f : -1.0f;
        col(0.55f, 0.35f, 0.22f);      box(b.x, 1.4f, b.z + zs * (b.d / 2 + 0.06f), 1.6f, 2.4f, 0.12f);      // door
        col(0.90f, 0.35f, 0.35f);      box(b.x, 2.75f, b.z + zs * (b.d / 2 + 0.6f), 3.2f, 0.12f, 1.4f);      // awning
        col(0.55f, 0.35f, 0.22f);      box(b.x + xs * (b.w / 2 + 0.06f), 1.4f, b.z, 0.12f, 2.4f, 1.6f);
    }
    glDisable(GL_LIGHTING);
    glBegin(GL_QUADS);
    for (size_t i = 0; i < blds.size(); i++) {
        const Bld &b = blds[i];
        for (int face = 0; face < 4; face++) {
            bool zf = face < 2; float s = (face % 2 == 0) ? 1.0f : -1.0f, len = zf ? b.w : b.d; int row = 0;
            for (float y = 4.2f; y < b.h - 1.2f; y += 3.2f, row++) {
                int c = 0;
                for (float u = -len / 2 + 1.6f; u < len / 2 - 1.0f; u += 2.8f, c++) {
                    winColor(night, (int)i * 131 + face * 57 + row * 17 + c * 29);
                    float y0 = y, y1 = y + 1.7f;
                    if (zf) { float zz = b.z + s * (b.d / 2 + 0.05f), x0 = b.x + u;
                        glVertex3f(x0, y0, zz); glVertex3f(x0 + 1.4f, y0, zz); glVertex3f(x0 + 1.4f, y1, zz); glVertex3f(x0, y1, zz); }
                    else    { float xx = b.x + s * (b.w / 2 + 0.05f), z0 = b.z + u;
                        glVertex3f(xx, y0, z0); glVertex3f(xx, y0, z0 + 1.4f); glVertex3f(xx, y1, z0 + 1.4f); glVertex3f(xx, y1, z0); }
                }
            }
        }
    }
    glEnd();
    glEnable(GL_LIGHTING);
}
static void pine(float x, float z, float sc) {                // layered conifer (no round blobs)
    col(0.50f, 0.34f, 0.18f); cyl(x, 0.18f, z, 0.30f * sc, 0.20f * sc, 1.7f * sc);
    static const float T[4][3] = { {2.3f, 2.7f, 1.3f}, {1.9f, 2.4f, 2.5f}, {1.45f, 2.1f, 3.6f}, {1.0f, 1.8f, 4.6f} };
    static const float C[4][3] = { {0.22f,0.62f,0.30f}, {0.27f,0.70f,0.34f}, {0.32f,0.76f,0.38f}, {0.40f,0.82f,0.44f} };
    for (int i = 0; i < 4; i++) { col(C[i][0], C[i][1], C[i][2]); cone(x, 0.18f + T[i][2] * sc, z, T[i][0] * sc, T[i][1] * sc); }
}
static void palm(float x, float z, float h, float seed) {      // coconut palm
    float bx = 0, bz = 0; const int seg = 7;
    col(0.62f, 0.46f, 0.28f);
    for (int k = 0; k < seg; k++) {
        float r1 = 0.30f - 0.15f * k / seg, r2 = 0.30f - 0.15f * (k + 1) / seg;
        cyl(x + bx, 0.18f + k * h / seg, z + bz, r1, r2, h / seg + 0.02f);
        bx += 0.10f * cosf(seed); bz += 0.10f * sinf(seed) + 0.03f;
    }
    float tx = x + bx, ty = 0.18f + h, tz = z + bz;
    glNormal3f(0, 1, 0);
    for (int f = 0; f < 9; f++) {
        float a = f * 2 * PI / 9 + seed, ca = cosf(a), sa = sinf(a), droop = 1.1f + 0.3f * (f % 3);
        col(0.20f + 0.05f * (f % 2), 0.66f, 0.26f);
        glBegin(GL_QUAD_STRIP);
        for (int s = 0; s <= 6; s++) {
            float t = s / 6.0f, r = t * 3.3f, y = ty + sinf(t * 2.0f) * 0.9f - t * t * droop, w = 0.45f * (1 - 0.7f * t);
            float px = tx + ca * r, pz = tz + sa * r;
            glVertex3f(px - sa * w, y, pz + ca * w); glVertex3f(px + sa * w, y, pz - ca * w);
        }
        glEnd();
    }
    col(0.45f, 0.30f, 0.15f); ball(tx + 0.25f, ty - 0.2f, tz, 0.2f); ball(tx - 0.2f, ty - 0.25f, tz + 0.15f, 0.2f);
}
static void drawTrees() {
    static const float P[] = { 14, 30, 46, 62 };
    for (int i = 0; i < 4; i++) for (int s = -1; s <= 1; s += 2) for (int e = -1; e <= 1; e += 2) {
        bool a = ((i + (s > 0) + (e > 0)) & 1) != 0;
        if (a) pine(s * P[i], e * 10.5f, 1.0f + 0.1f * i); else palm(s * P[i], e * 10.5f, 6.5f + i * 0.4f, i + s + e);
        if (a) palm(e * 10.5f, s * P[i], 6.8f, i * 1.3f + e); else pine(e * 10.5f, s * P[i], 1.1f);
    }
}
static void streetLight(float x, float z, float dx, float dz) {
    col(0.35f, 0.38f, 0.42f); cyl(x, 0.18f, z, 0.11f, 0.08f, 7.2f);
    if (dx != 0) box(x + dx * 1.2f, 7.5f, z, 2.4f, 0.14f, 0.14f); else box(x, 7.5f, z + dz * 1.2f, 0.14f, 0.14f, 2.4f);
    float bx = x + dx * 2.4f, bz = z + dz * 2.4f;
    if (isNight()) {
        glowOn(1.0f, 0.92f, 0.60f); ball(bx, 7.3f, bz, 0.38f); glowOff();
        glDisable(GL_LIGHTING); glEnable(GL_BLEND); glBlendFunc(GL_SRC_ALPHA, GL_ONE); glDepthMask(GL_FALSE);
        glColor4f(1.0f, 0.92f, 0.55f, 0.26f); flat(bx, bz, 9, 9, 0.06f);
        glColor4f(1.0f, 0.92f, 0.55f, 0.35f); ball(bx, 7.3f, bz, 0.9f);
        glDepthMask(GL_TRUE); glDisable(GL_BLEND); glEnable(GL_LIGHTING);
    } else { col(0.95f, 0.95f, 0.85f); ball(bx, 7.3f, bz, 0.38f); }
}
static void drawLights() {
    static const float D[3] = { 22, 40, 58 };
    for (int i = 0; i < 3; i++) for (int s = -1; s <= 1; s += 2) for (int e = -1; e <= 1; e += 2) {
        streetLight(s * D[i], e * 8.0f, 0, -e * 1.0f);
        streetLight(e * 8.0f, s * D[i], -e * 1.0f, 0);
    }
}
static void signalHead(float x, float z, float fx, float fz, int state, bool walkGreen) {
    col(0.30f, 0.32f, 0.36f); cyl(x, 0.18f, z, 0.13f, 0.13f, 5.6f);
    col(0.12f, 0.12f, 0.14f);
    if (fx != 0) box(x, 6.4f, z, 0.55f, 2.5f, 1.0f); else box(x, 6.4f, z, 1.0f, 2.5f, 0.55f);
    float yy[3] = { 7.25f, 6.4f, 5.55f };
    float cr[3][3] = { {1, 0.15f, 0.15f}, {1, 0.80f, 0.15f}, {0.15f, 1, 0.30f} };
    int on = (state == 0) ? 0 : (state == 1 ? 1 : 2);
    for (int k = 0; k < 3; k++) {
        if (k == on) glowOn(cr[k][0], cr[k][1], cr[k][2]); else { glowOff(); col(cr[k][0] * 0.25f, cr[k][1] * 0.25f, cr[k][2] * 0.25f); }
        ball(x + fx * 0.32f, yy[k], z + fz * 0.32f, 0.34f);
    }
    glowOff();
    if (isNight() || isRainy())                                       // glow around the active lamp
        halo(x + fx * 0.32f, yy[on], z + fz * 0.32f, 0.85f, cr[on][0], cr[on][1], cr[on][2], 0.30f);
    // pedestrian lamp (lower)
    col(0.12f, 0.12f, 0.14f);
    if (fx != 0) box(x, 3.2f, z, 0.4f, 0.8f, 0.5f); else box(x, 3.2f, z, 0.5f, 0.8f, 0.4f);
    if (walkGreen) glowOn(0.2f, 1.0f, 0.4f); else glowOn(1.0f, 0.2f, 0.2f);
    ball(x + fx * 0.25f, 3.2f, z + fz * 0.25f, 0.22f);
    glowOff();
}
// blinking yellow caution lamp on top of the signal pole (rain only)
static void rainBeacon(float x, float z) {
    if (!isRainy()) return;
    col(0.15f, 0.15f, 0.17f); cyl(x, 7.65f, z, 0.06f, 0.06f, 0.35f);
    bool on = (((int)(realTime * 2.5f)) & 1) != 0;
    if (on) glowOn(1.0f, 0.78f, 0.10f); else { glowOff(); col(0.35f, 0.28f, 0.05f); }
    ball(x, 8.2f, z, 0.32f); glowOff();
    if (on) halo(x, 8.2f, z, 1.0f, 1.0f, 0.78f, 0.10f, 0.30f);
}
static void drawSignals() {
    int h = sigState(0), v = sigState(1); bool w = walkSignalOn();
    signalHead(-12.0f, -7.8f, -1, 0, h, w);
    signalHead(12.0f, 7.8f, 1, 0, h, w);
    signalHead(7.8f, -12.0f, 0, -1, v, w);
    signalHead(-7.8f, 12.0f, 0, 1, v, w);
    rainBeacon(-12.0f, -7.8f); rainBeacon(12.0f, 7.8f); rainBeacon(7.8f, -12.0f); rainBeacon(-7.8f, 12.0f);
}

// ---------------------------------------------------------------------
//  sky (stars + moon at night)
// ---------------------------------------------------------------------
static void drawSky() {
    float a = clampf(1.0f - dayLevel * 1.6f, 0.0f, 1.0f) * (1.0f - rainAmt * 0.85f);
    if (a <= 0.01f) return;
    glMatrixMode(GL_MODELVIEW); glPushMatrix(); glLoadIdentity();
    gluLookAt(0, 0, 0, camTX - eyeX, -eyeY, camTZ - eyeZ, 0, 1, 0);
    glDisable(GL_LIGHTING); glDisable(GL_FOG); glDisable(GL_DEPTH_TEST); glDepthMask(GL_FALSE);
    glEnable(GL_BLEND); glBlendFunc(GL_SRC_ALPHA, GL_ONE_MINUS_SRC_ALPHA);
    glPointSize(2.0f);
    glBegin(GL_POINTS);
    for (int i = 0; i < NSTAR; i++) {
        float tw = 0.65f + 0.35f * sinf(realTime * 2.0f + starV[i][3] * 10.0f);
        glColor4f(1.0f, 1.0f, 0.92f, a * tw);
        glVertex3f(starV[i][0] * 150.0f, starV[i][1] * 150.0f, starV[i][2] * 150.0f);
    }
    glEnd();
    glPushMatrix(); glTranslatef(-85.0f, 95.0f, -110.0f);                                  // moon
    glColor4f(1.0f, 1.0f, 0.88f, a); glutSolidSphere(9.0, 20, 16);
    glColor4f(1.0f, 1.0f, 0.85f, a * 0.18f); glutSolidSphere(14.0, 20, 16);
    glPopMatrix();
    glDisable(GL_BLEND); glEnable(GL_DEPTH_TEST); glDepthMask(GL_TRUE);
    glEnable(GL_LIGHTING); glEnable(GL_FOG);
    glPopMatrix();
}

// ---------------------------------------------------------------------
//  vehicles
// ---------------------------------------------------------------------
static void headlights(float x, float y, float zs, bool broken) {
    if (broken) { glowOff(); col(0.35f, 0.35f, 0.35f); }
    else if (isNight()) glowOn(1.0f, 0.95f, 0.65f); else { glowOff(); col(1.0f, 1.0f, 0.90f); }
    ball(x, y, zs, 0.2f); ball(x, y, -zs, 0.2f); glowOff();
}
static void taillights(bool braking, float x, float y, float zs) {
    if (braking) glowOn(1.0f, 0.15f, 0.15f); else { glowOff(); col(0.65f, 0.12f, 0.12f); }
    ball(x, y, zs, 0.18f); ball(x, y, -zs, 0.18f); glowOff();
}
static void wheelGfx(float x, float y, float z, float r) {
    col(0.12f, 0.12f, 0.14f);
    glPushMatrix(); glTranslatef(x, y, z); glScalef(r, r, r * 0.45f); glutSolidSphere(1.0, 12, 10); glPopMatrix();
    col(0.75f, 0.75f, 0.78f); ball(x, y, z + (z > 0 ? 0.12f : -0.12f), r * 0.45f);
}
static void drawCar(float L, float r, float g, float b, bool braking, float dmg) {
    float W = 2.0f;
    col(r, g, b); box(0, 0.62f, 0, L, 0.62f, W);
    box(-0.30f * L, 1.0f, 0, 0.30f * L, 0.30f, W);                                    // trunk
    if (dmg > 0.01f) {                                                               // hood thrown up + crumpled nose
        glPushMatrix(); glTranslatef(0.06f * L, 0.98f, 0); glRotatef(dmg * 24.0f, 0, 0, 1);
        col(r * 0.8f, g * 0.8f, b * 0.8f); box(0.20f * L, 0, 0, 0.40f * L, 0.12f, W * 0.95f); glPopMatrix();
        col(0.18f, 0.15f, 0.12f); box(0.5f * L - 0.15f - 0.3f * dmg, 0.62f, 0, 0.30f, 0.55f, W * 0.9f);
    } else { box(0.27f * L, 1.0f, 0, 0.42f * L, 0.30f, W); }
    col(0.55f, 0.82f, 0.95f); box(-0.04f * L, 1.35f, 0, 0.44f * L, 0.52f, W * 0.9f);        // glass
    col(r * 0.9f, g * 0.9f, b * 0.9f); box(-0.04f * L, 1.64f, 0, 0.40f * L, 0.07f, W * 0.86f);  // roof
    wheelGfx(0.30f * L, 0.38f, W / 2 - 0.02f, 0.38f); wheelGfx(0.30f * L, 0.38f, -W / 2 + 0.02f, 0.38f);
    wheelGfx(-0.30f * L, 0.38f, W / 2 - 0.02f, 0.38f); wheelGfx(-0.30f * L, 0.38f, -W / 2 + 0.02f, 0.38f);
    headlights(L / 2, 0.75f, 0.7f, dmg > 0.3f); taillights(braking, -L / 2, 0.75f, 0.7f);
}
static void drawBus(float L, float r, float g, float b, bool braking) {
    col(r, g, b); box(0, 1.8f, 0, L, 2.8f, 2.5f);
    col(0.55f, 0.82f, 0.95f); box(0, 2.35f, 0, L - 0.6f, 1.0f, 2.54f);
    col(1.0f, 1.0f, 1.0f); box(0, 3.25f, 0, L - 0.3f, 0.12f, 2.4f);
    for (int s = -1; s <= 1; s += 2) { wheelGfx(0.30f * L, 0.5f, s * 1.2f, 0.52f); wheelGfx(-0.30f * L, 0.5f, s * 1.2f, 0.52f); }
    headlights(L / 2, 0.9f, 0.9f, false); taillights(braking, -L / 2, 0.9f, 0.9f);
}
static void drawTruck(float L, float r, float g, float b, bool braking) {
    col(0.95f, 0.85f, 0.30f); box(0.36f * L, 1.5f, 0, 0.28f * L, 2.2f, 2.4f);
    col(0.55f, 0.82f, 0.95f); box(0.43f * L, 2.0f, 0, 0.14f * L, 0.9f, 2.44f);
    col(r, g, b); box(-0.17f * L, 2.0f, 0, 0.60f * L, 2.9f, 2.4f);
    col(1.0f, 1.0f, 1.0f); box(-0.17f * L, 2.2f, 0, 0.58f * L, 0.15f, 2.45f);
    for (int s = -1; s <= 1; s += 2) { wheelGfx(0.36f * L, 0.5f, s * 1.15f, 0.5f); wheelGfx(-0.08f * L, 0.5f, s * 1.15f, 0.5f); wheelGfx(-0.30f * L, 0.5f, s * 1.15f, 0.5f); }
    headlights(L / 2, 0.8f, 0.9f, false); taillights(braking, -L / 2, 0.8f, 0.9f);
}
static void drawBike(float r, float g, float b, float pedal) {
    // bicycle, +x forward, wheels in the XY plane, rider sits upright facing forward
    col(0.10f, 0.10f, 0.12f);
    glPushMatrix(); glTranslatef(-0.55f, 0.36f, 0); glRotatef(-pedal * 40.0f, 0, 0, 1); glutSolidTorus(0.035, 0.34, 8, 18); glPopMatrix();
    glPushMatrix(); glTranslatef(0.55f, 0.36f, 0); glRotatef(-pedal * 40.0f, 0, 0, 1); glutSolidTorus(0.035, 0.34, 8, 18); glPopMatrix();
    col(r, g, b);
    strut(0.0f, 0.36f, -0.20f, 0.95f, 0, 0.05f);      // seat tube
    strut(-0.20f, 0.95f, 0.48f, 0.92f, 0, 0.05f);     // top tube
    strut(0.0f, 0.36f, 0.48f, 0.92f, 0, 0.05f);       // down tube
    strut(0.48f, 0.92f, 0.55f, 0.36f, 0, 0.05f);      // fork
    strut(0.0f, 0.36f, -0.55f, 0.36f, 0, 0.04f);      // chain stay
    strut(-0.20f, 0.95f, -0.55f, 0.36f, 0, 0.04f);    // seat stay
    col(0.15f, 0.15f, 0.17f);
    box(-0.22f, 1.0f, 0, 0.30f, 0.06f, 0.15f);        // seat
    box(0.48f, 1.02f, 0, 0.05f, 0.05f, 0.55f);        // handlebar
    strut(0.48f, 0.92f, 0.46f, 1.02f, 0, 0.05f);
    // pedals + rider legs
    float a = pedal * 3.0f; float px[2], py[2];
    for (int s = 0; s < 2; s++) { float aa = a + s * PI; px[s] = 0.0f + 0.17f * cosf(aa); py[s] = 0.36f + 0.17f * sinf(aa); }
    col(0.35f, 0.35f, 0.38f);
    for (int s = 0; s < 2; s++) { float z = s == 0 ? 0.14f : -0.14f; strut(0, 0.36f, px[s], py[s], z, 0.04f); box(px[s], py[s], z * 1.5f, 0.16f, 0.03f, 0.08f); }
    float hx = -0.20f, hy = 1.02f;
    for (int s = 0; s < 2; s++) {
        float z = s == 0 ? 0.14f : -0.14f, dx = px[s] - hx, dy = py[s] - hy, d = sqrtf(dx * dx + dy * dy);
        float aL = 0.46f, h = sqrtf(fmaxf(0.0f, aL * aL - d * d / 4)), mx = hx + dx / 2, my = hy + dy / 2;
        float nx = -dy / d, ny = dx / d; if (nx < 0) { nx = -nx; ny = -ny; }              // knee points forward
        float kx = mx + nx * h, ky = my + ny * h;
        col(0.18f, 0.20f, 0.35f); strut(hx, hy, kx, ky, z, 0.12f); strut(kx, ky, px[s], py[s], z, 0.10f);
    }
    // torso leaning forward, head up, arms to the handlebar
    col(0.95f, 0.45f, 0.30f); strut(-0.20f, 1.05f, 0.05f, 1.62f, 0, 0.30f);
    col(SKIN[1][0], SKIN[1][1], SKIN[1][2]); ball(0.12f, 1.82f, 0, 0.14f);
    col(0.95f, 0.85f, 0.15f); box(0.12f, 1.94f, 0, 0.30f, 0.09f, 0.28f);                      // helmet
    for (int s = -1; s <= 1; s += 2) { col(0.95f, 0.45f, 0.30f); strut(0.05f, 1.55f, 0.48f, 1.04f, s * 0.22f, 0.09f); }
}
static void drawAmbulance(float T) {
    float x, z; if (!ambPose(T, x, z)) return;
    glPushMatrix(); glTranslatef(x, 0.02f, z);
    col(0.98f, 0.98f, 0.98f); box(0, 1.65f, 0, 6.2f, 2.2f, 2.3f);
    col(0.92f, 0.15f, 0.15f); box(0, 1.1f, 0, 6.22f, 0.35f, 2.32f);
    col(0.55f, 0.82f, 0.95f); box(2.3f, 2.1f, 0, 0.8f, 0.9f, 2.34f);
    col(0.92f, 0.15f, 0.15f);
    for (int s = -1; s <= 1; s += 2) { box(-0.4f, 2.0f, s * 1.17f, 1.0f, 0.28f, 0.05f); box(-0.4f, 2.0f, s * 1.17f, 0.28f, 1.0f, 0.05f); }
    col(0.25f, 0.25f, 0.28f); box(0.6f, 2.85f, 0, 0.6f, 0.2f, 1.8f);
    int fl = ((int)(realTime * 6)) & 1;
    if (fl) glowOn(1.0f, 0.1f, 0.1f); else glowOn(0.15f, 0.35f, 1.0f); ball(0.6f, 3.1f, 0.65f, 0.26f);
    if (fl) glowOn(0.15f, 0.35f, 1.0f); else glowOn(1.0f, 0.1f, 0.1f); ball(0.6f, 3.1f, -0.65f, 0.26f);
    glowOff();
    for (int s = -1; s <= 1; s += 2) { wheelGfx(2.0f, 0.45f, s * 1.1f, 0.45f); wheelGfx(-2.0f, 0.45f, s * 1.1f, 0.45f); }
    headlights(3.1f, 0.85f, 0.8f, false); taillights(false, -3.1f, 0.85f, 0.8f);
    // flashing light glow on the road + beacon halos (stronger at night)
    float ga = isNight() ? 0.30f : 0.12f;
    glDisable(GL_LIGHTING); glEnable(GL_BLEND); glBlendFunc(GL_SRC_ALPHA, GL_ONE); glDepthMask(GL_FALSE);
    if (fl) glColor4f(1.0f, 0.1f, 0.1f, ga); else glColor4f(0.15f, 0.35f, 1.0f, ga);
    flat(0.6f, 0, 15, 11, 0.07f);
    if (fl) glColor4f(1.0f, 0.1f, 0.1f, 0.45f); else glColor4f(0.15f, 0.35f, 1.0f, 0.45f);
    ball(0.6f, 3.1f, 0.65f, 0.85f);
    if (fl) glColor4f(0.15f, 0.35f, 1.0f, 0.45f); else glColor4f(1.0f, 0.1f, 0.1f, 0.45f);
    ball(0.6f, 3.1f, -0.65f, 0.85f);
    if (isNight()) {                                                                     // headlight beam
        glColor4f(1.0f, 0.95f, 0.7f, 0.20f);
        glBegin(GL_QUADS);
        glVertex3f(3.1f, 0.08f, -0.9f); glVertex3f(3.1f, 0.08f, 0.9f);
        glVertex3f(14.0f, 0.08f, 4.0f); glVertex3f(14.0f, 0.08f, -4.0f);
        glEnd();
    }
    glDepthMask(GL_TRUE); glDisable(GL_BLEND); glEnable(GL_LIGHTING);
    glPopMatrix();
}
// police patrol car: dark blue body, white doors, red/blue light bar, drives in from the east (heading -x)
static void drawPolice(float T) {
    float x, z; if (!policePose(T, x, z)) return;
    const float L = 4.6f;
    glPushMatrix(); glTranslatef(x, 0.02f, z); glRotatef(180.0f, 0, 1, 0);
    bool braking = (T > tl.polArrive - 1.3f && T < tl.polArrive);
    drawCar(L, 0.10f, 0.18f, 0.55f, braking, 0.0f);
    col(0.97f, 0.97f, 0.99f); box(-0.10f, 0.62f, 0, 1.7f, 0.40f, 2.04f);                 // white doors
    col(0.97f, 0.97f, 0.99f); box(-0.04f * L, 1.69f, 0, 0.30f * L, 0.05f, 1.6f);          // white roof panel
    col(0.15f, 0.15f, 0.18f); box(-0.04f * L, 1.78f, 0, 0.55f, 0.12f, 1.5f);             // light bar base
    int fl = ((int)(realTime * 7)) & 1;
    if (fl) glowOn(1.0f, 0.1f, 0.1f); else glowOn(0.15f, 0.35f, 1.0f); ball(-0.04f * L, 1.95f, 0.5f, 0.22f);
    if (fl) glowOn(0.15f, 0.35f, 1.0f); else glowOn(1.0f, 0.1f, 0.1f); ball(-0.04f * L, 1.95f, -0.5f, 0.22f);
    glowOff();
    float ga = isNight() ? 0.30f : 0.12f;
    glDisable(GL_LIGHTING); glEnable(GL_BLEND); glBlendFunc(GL_SRC_ALPHA, GL_ONE); glDepthMask(GL_FALSE);
    if (fl) glColor4f(1.0f, 0.1f, 0.1f, ga); else glColor4f(0.15f, 0.35f, 1.0f, ga);
    flat(0, 0, 13, 9, 0.075f);
    if (fl) glColor4f(1.0f, 0.1f, 0.1f, 0.45f); else glColor4f(0.15f, 0.35f, 1.0f, 0.45f);
    ball(-0.04f * L, 1.95f, 0.5f, 0.8f);
    if (fl) glColor4f(0.15f, 0.35f, 1.0f, 0.45f); else glColor4f(1.0f, 0.1f, 0.1f, 0.45f);
    ball(-0.04f * L, 1.95f, -0.5f, 0.8f);
    glDepthMask(GL_TRUE); glDisable(GL_BLEND); glEnable(GL_LIGHTING);
    glPopMatrix();
}
static void drawVehicle(int i) {
    const Veh &v = veh[i]; float x, z, yaw = laneYaw(v.lane), dmg = 0;
    if (v.actor && accState == ACC_RUN) { int k = (act[0].idx == i) ? 0 : 1; actorPose(k, x, z, yaw, dmg); }
    else vehXZ(v.lane, v.pos, x, z);
    glPushMatrix(); glTranslatef(x, 0.02f, z); glRotatef(yaw, 0, 1, 0);
    bool br = v.braking || dmg > 0.01f;
    if (v.type == CAR) drawCar(v.len, v.r, v.g, v.b, br, dmg);
    else if (v.type == BUS) drawBus(v.len, v.r, v.g, v.b, br);
    else if (v.type == TRUCK) drawTruck(v.len, v.r, v.g, v.b, br);
    else drawBike(v.r, v.g, v.b, v.pedal);
    if ((isNight() || isRainy()) && v.type != BIKE && dmg < 0.3f) {
        glDisable(GL_LIGHTING); glEnable(GL_BLEND); glBlendFunc(GL_SRC_ALPHA, GL_ONE); glDepthMask(GL_FALSE);
        glColor4f(1.0f, 0.95f, 0.7f, isNight() ? 0.22f : 0.10f);
        glBegin(GL_QUADS);
        glVertex3f(v.len / 2, 0.07f, -0.8f); glVertex3f(v.len / 2, 0.07f, 0.8f);
        glVertex3f(v.len / 2 + 10, 0.07f, 3.0f); glVertex3f(v.len / 2 + 10, 0.07f, -3.0f);
        glEnd();
        glDepthMask(GL_TRUE); glDisable(GL_BLEND); glEnable(GL_LIGHTING);
    }
    glPopMatrix();
}

// ---------------------------------------------------------------------
//  people
// ---------------------------------------------------------------------
static void limb(float len, float w) { glPushMatrix(); glTranslatef(0, -len / 2, 0); glScalef(w, len, w); glutSolidCube(1.0); glPopMatrix(); }
static void drawHuman(float x, float y, float z, float yaw, const Look &L, int mode, float anim) {
    glPushMatrix(); glTranslatef(x, y, z); glRotatef(yaw, 0, 1, 0);
    if (mode == M_LYING) glRotatef(90, 0, 0, 1);
    if (mode == M_CRY) glTranslatef(0, fabsf(sinf(anim * 3.0f)) * 0.025f, 0);
    float legL = 0, legR = 0, saL = 3, saR = 3, eaL = 0, eaR = 0, tilt = 0;
    switch (mode) {
    case M_WALK:  legL = sinf(anim) * 32; legR = -legL; saL = -legL * 0.8f; saR = legL * 0.8f; break;
    case M_CRY:   saL = saR = 58; eaL = eaR = 108; tilt = 22; break;
    case M_SHOUT: saR = 165 + sinf(anim * 1.6f) * 18; eaR = 12; saL = 4; break;
    case M_HEAD:  saL = saR = 150; eaL = eaR = 45; tilt = 12; break;
    case M_CARRY: saL = saR = 72; eaL = eaR = 6; legL = sinf(anim) * 22; legR = -legL; break;
    case M_PHONE: saR = 55; eaR = 125; saL = 4; break;
    default: break;
    }
    col(L.pa[0], L.pa[1], L.pa[2]);                                                      // legs
    for (int s = -1; s <= 1; s += 2) {
        glPushMatrix(); glTranslatef(0, 0.85f, s * 0.11f); glRotatef(s > 0 ? legL : legR, 0, 0, 1);
        limb(0.85f, 0.15f); glTranslatef(0.05f, -0.85f, 0); col(0.08f, 0.08f, 0.10f); box(0, 0.04f, 0, 0.26f, 0.08f, 0.14f);
        col(L.pa[0], L.pa[1], L.pa[2]); glPopMatrix();
    }
    col(L.sh[0], L.sh[1], L.sh[2]); box(0, 1.15f, 0, 0.24f, 0.62f, 0.44f);               // torso
    if (L.vest) { col(1.0f, 0.55f, 0.05f); box(0, 1.15f, 0, 0.27f, 0.50f, 0.46f); col(0.95f, 0.95f, 0.70f); box(0, 1.12f, 0, 0.28f, 0.07f, 0.47f); }
    for (int s = -1; s <= 1; s += 2) {                                                   // arms
        float sa = s > 0 ? saL : saR, ea = s > 0 ? eaL : eaR;
        glPushMatrix(); glTranslatef(0, 1.42f, s * 0.27f); glRotatef(sa, 0, 0, 1);
        col(L.sh[0], L.sh[1], L.sh[2]); limb(0.30f, 0.10f);
        glTranslatef(0, -0.30f, 0); glRotatef(ea, 0, 0, 1);
        col(SKIN[L.skin][0], SKIN[L.skin][1], SKIN[L.skin][2]); limb(0.28f, 0.085f); glPopMatrix();
    }
    glPushMatrix(); glTranslatef(0, 1.48f, 0); glRotatef(tilt, 0, 0, 1);                 // head
    col(SKIN[L.skin][0], SKIN[L.skin][1], SKIN[L.skin][2]); ball(0, 0.13f, 0, 0.13f);
    col(0.10f, 0.07f, 0.05f); box(-0.02f, 0.22f, 0, 0.24f, 0.07f, 0.25f);
    if (L.cap) {                                                                         // police cap
        col(0.08f, 0.12f, 0.35f); box(0, 0.27f, 0, 0.29f, 0.09f, 0.29f);
        col(0.05f, 0.07f, 0.20f); box(0.15f, 0.24f, 0, 0.13f, 0.03f, 0.24f);
    }
    if (mode != M_LYING) { col(0.05f, 0.05f, 0.05f); ball(0.12f, 0.15f, 0.05f, 0.016f); ball(0.12f, 0.15f, -0.05f, 0.016f); }
    if (mode == M_CRY) {                                                                 // tears
        for (int k = 0; k < 4; k++) {
            float f = fmodf(anim * 0.35f + k * 0.25f, 1.0f); glowOn(0.4f, 0.7f, 1.0f);
            ball(0.12f, 0.14f - f * 0.35f, (k % 2 ? 0.05f : -0.05f), 0.02f);
        }
        glowOff();
    }
    glPopMatrix();
    glPopMatrix();
}
static void addBubble(float x, float y, float z, const char *t, int c) {
    Bubble b; b.x = x; b.y = y; b.z = z; b.col = c; strncpy(b.txt, t, 47); b.txt[47] = 0; bubbles.push_back(b);
}
static void drawPeople() {
    bubbles.clear();
    // People keep walking along the pavement while vehicle signals change.
    for (int i = 0; i < 8; i++) {
        const WalkPed &p = sidewalkPeds[i];
        float x = p.axis == 0 ? p.pos : p.side * 9.7f;
        float z = p.axis == 0 ? p.side * 9.7f : p.pos;
        float yaw = p.axis == 0 ? (p.dir > 0 ? 0.0f : 180.0f) : (p.dir > 0 ? -90.0f : 90.0f);
        Look L; for (int k = 0; k < 3; k++) L.sh[k] = p.sh[k];
        L.pa[0] = 0.22f; L.pa[1] = 0.25f; L.pa[2] = 0.42f; L.skin = p.skin; L.vest = false;
        drawHuman(x, 0.18f, z, yaw, L, M_WALK, p.anim);
    }
    for (int i = 0; i < 8; i++) {                                    // signal-controlled crossing pedestrians
        const Ped &p = peds[i];
        float x, z; pedXZ(p, x, z);
        // Waiting people stand on the pavement behind the curb; the pavement is 0.18 high.
        float lift = 0.18f * clampf((fabsf(p.t) - 7.0f) / 0.5f, 0, 1);
        Look L; for (int k = 0; k < 3; k++) L.sh[k] = p.sh[k]; L.pa[0] = 0.22f; L.pa[1] = 0.25f; L.pa[2] = 0.45f; L.skin = p.skin; L.vest = false;
        drawHuman(x, lift, z, pedYaw(p), L, p.state == 1 ? M_WALK : M_STAND, p.anim);
    }
    float T = accT;
    for (int i = 0; i < 6; i++) {                                    // people standing on the pavement / bystanders
        const Bys &b = bys[i]; if (!b.visible) continue;
        int mode = M_STAND; float yaw = b.yaw;
        if (accState != ACC_RUN || T < tl.impact + b.delay) { yaw = atan2f(-(0 - b.z), 0 - b.x) * 180.0f / PI; }
        else if (bysWalking(i)) mode = M_WALK;
        else if (T < tl.disperse) mode = b.role;
        float lift = (fabsf(b.x) > 7.0f && fabsf(b.z) > 7.0f) ? 0.18f : 0.0f;
        drawHuman(b.x, lift, b.z, yaw, b.look, mode, b.anim);
        if (accState == ACC_RUN && T > tl.cry && T < tl.disperse && mode == b.role) {
            int ph = ((int)(T * 0.35f + i)) % 2;
            const char *txt = 0;
            // The text depends on the stage. "Call the ambulance" is only shown
            // BEFORE the ambulance arrives; afterwards people react to its arrival.
            int stage = (T < tl.arrive) ? 0 : (T < tl.depart ? 1 : 2);
            if (stage == 0) {
                if (b.role == M_SHOUT) txt = ph ? "Help! Somebody help!" : "Please hurry!";
                else if (b.role == M_PHONE) txt = ph ? "Hello? Ambulance!" : "Come quickly, accident!";
                else if (b.role == M_HEAD) txt = ph ? "My head... oh no" : "Is he alive?!";
                else txt = (i == 0) ? (ph ? "Please wake up..." : "*sobbing*") : (ph ? "Oh God... *crying*" : "Somebody save him!");
            } else if (stage == 1) {
                if (b.role == M_SHOUT) txt = ph ? "Over here, please hurry!" : "Save him, please!";
                else if (b.role == M_PHONE) txt = ph ? "They are here, thank you!" : "The ambulance has arrived!";
                else if (b.role == M_HEAD) txt = ph ? "Please let him live..." : "Thank God they came";
                else txt = (i == 0) ? (ph ? "Please be okay..." : "*sobbing*") : (ph ? "*crying*" : "Please save him!");
            } else {
                if (b.role == M_SHOUT) txt = ph ? "Take him quickly!" : "He will be okay...";
                else if (b.role == M_PHONE) txt = ph ? "Calling his family..." : "He is going to hospital";
                else if (b.role == M_HEAD) txt = ph ? "Please let him be okay..." : "Oh God...";
                else txt = ph ? "*sobbing*" : "Take care of him...";
            }
            addBubble(b.x, 2.5f, b.z, txt, b.role == M_SHOUT || b.role == M_PHONE ? 1 : 0);
        }
    }
    if (accState == ACC_RUN && T >= tl.impact) {                     // injured person + paramedics
        Team tm = teamPose(T);
        Look pl; pl.sh[0] = 0.35f; pl.sh[1] = 0.65f; pl.sh[2] = 0.95f; pl.pa[0] = 0.25f; pl.pa[1] = 0.25f; pl.pa[2] = 0.35f; pl.skin = 1; pl.vest = false;
        if (tm.patVis && T < tl.depart) {
            if (tm.onStr) drawHuman(tm.x + 0.9f, tm.strY + 0.22f, tm.z, 0, pl, M_LYING, 0);
            else drawHuman(PAT_X + 0.85f, 0.27f, PAT_Z, 0, pl, M_LYING, 0);
        }
        if (tm.vis || (T >= tl.walk && T < tl.depart && tm.patVis)) {
            glPushMatrix(); glTranslatef(tm.x, tm.strY, tm.z);
            col(0.85f, 0.88f, 0.92f); box(0, 0, 0, 2.2f, 0.08f, 0.72f);
            col(0.35f, 0.38f, 0.42f); box(0, -0.25f, 0.3f, 2.0f, 0.05f, 0.05f); box(0, -0.25f, -0.3f, 2.0f, 0.05f, 0.05f);
            glPopMatrix();
        }
        if (tm.vis) {
            Look pm; pm.sh[0] = 0.15f; pm.sh[1] = 0.65f; pm.sh[2] = 0.45f; pm.pa[0] = 0.15f; pm.pa[1] = 0.25f; pm.pa[2] = 0.30f; pm.skin = 0; pm.vest = true;
            float an = T * 6.0f;
            for (int s = -1; s <= 1; s += 2) drawHuman(tm.x + s * 1.35f, 0, tm.z, tm.yaw, pm, M_CARRY, tm.moving ? an : 0);
        }
    }
    if (accState == ACC_RUN && T >= tl.polOut) {                     // police officers
        for (int k = 0; k < 2; k++) {
            Officer o = officerPose(k, T); if (!o.vis) continue;
            Look po; po.sh[0] = 0.10f; po.sh[1] = 0.18f; po.sh[2] = 0.50f;
            po.pa[0] = 0.07f; po.pa[1] = 0.09f; po.pa[2] = 0.22f; po.skin = (k == 0 ? 0 : 1); po.vest = false; po.cap = true;
            int mode = o.moving ? M_WALK : (k == 0 ? M_PHONE : M_SHOUT);
            drawHuman(o.x, 0.0f, o.z, o.yaw, po, mode, T * 6.0f + k * 2.0f);
            if (!o.moving && T < tl.polBoard) {
                int ph = ((int)(T * 0.35f + k)) % 2; const char *txt;
                if (k == 0) txt = ph ? "Control, we have a collision." : "Ambulance is already here.";
                else        txt = ph ? "Please stay back!" : "Keep the road clear!";
                addBubble(o.x, 2.5f, o.z, txt, 1);
            }
        }
    }
}
static void drawAccidentExtras() {
    if (accState != ACC_RUN) return;
    float T = accT;
    if (T >= tl.impact + 1.0f && T < tl.clear) {
        static const float C[5][2] = { {-3.2f,-6.6f}, {-4.2f,-1.2f}, {-6.2f,-3.0f}, {9.2f,-1.0f}, {4.5f,-8.6f} };
        for (int i = 0; i < 5; i++) {
            col(1.0f, 0.45f, 0.08f); cone(C[i][0], 0.02f, C[i][1], 0.38f, 0.9f);
            col(1.0f, 1.0f, 1.0f); box(C[i][0], 0.35f, C[i][1], 0.5f, 0.12f, 0.5f);
            col(0.2f, 0.2f, 0.2f); box(C[i][0], 0.03f, C[i][1], 0.8f, 0.05f, 0.8f);
        }
    }
    if (T >= tl.impact && T < tl.fireOut) {                          // flames on the red car
        float x, z, yaw, dm; actorPose(0, x, z, yaw, dm);
        float fxv = cosf(yaw * PI / 180.0f) * 1.7f, fzv = -sinf(yaw * PI / 180.0f) * 1.7f;
        glDisable(GL_LIGHTING);
        for (int i = 0; i < 4; i++) {
            float f = 0.7f + 0.4f * sinf(realTime * 13.0f + i * 1.9f);
            glColor3f(1.0f, 0.35f + 0.25f * i / 3.0f, 0.05f);
            cone(x + fxv + (i - 1.5f) * 0.25f, 1.15f, z + fzv + sinf(i * 2.0f) * 0.3f, 0.28f, 1.1f * f);
        }
        glEnable(GL_LIGHTING);
    }
}
static void drawParticles() {
    glDisable(GL_LIGHTING); glEnable(GL_BLEND); glBlendFunc(GL_SRC_ALPHA, GL_ONE_MINUS_SRC_ALPHA); glDepthMask(GL_FALSE);
    for (size_t i = 0; i < pts.size(); i++) {
        const Pt &p = pts[i]; float a = p.life / p.maxlife;
        if (p.kind == 1) { glColor4f(0.35f, 0.35f, 0.38f, 0.55f * a); ball(p.x, p.y, p.z, 0.35f + (1 - a) * 1.1f); }
        else { glColor4f(1.0f, 0.85f, 0.2f, 1.0f); ball(p.x, p.y, p.z, 0.07f); }
    }
    glDepthMask(GL_TRUE); glDisable(GL_BLEND); glEnable(GL_LIGHTING);
}
static void drawRain() {
    if (rainAmt < 0.02f) return;
    int n = (int)(NRAIN * rainAmt);
    glPushMatrix(); glTranslatef(camTX, 0, camTZ);                   // rain follows the camera target
    glDisable(GL_LIGHTING); glEnable(GL_BLEND); glBlendFunc(GL_SRC_ALPHA, GL_ONE_MINUS_SRC_ALPHA);
    glColor4f(0.60f, 0.72f, 0.95f, 0.65f);
    glBegin(GL_LINES);
    for (int i = 0; i < n; i++) { glVertex3f(rainX[i], rainY[i], rainZ[i]); glVertex3f(rainX[i] - 0.15f, rainY[i] + 1.3f, rainZ[i]); }
    glEnd();
    glDisable(GL_BLEND); glEnable(GL_LIGHTING);
    glPopMatrix();
}

// ---------------------------------------------------------------------
//  2D raster algorithms for the mini-map: DDA, Bresenham, Midpoint circle
// ---------------------------------------------------------------------
static void ddaLine(int x1, int y1, int x2, int y2) {
    int dx = x2 - x1, dy = y2 - y1, steps = std::max(abs(dx), abs(dy)); if (steps == 0) steps = 1;
    float xi = dx / (float)steps, yi = dy / (float)steps, x = (float)x1, y = (float)y1;
    for (int i = 0; i <= steps; i++) { glVertex2i((int)(x + 0.5f), (int)(y + 0.5f)); x += xi; y += yi; }
}
static void bresenham(int x0, int y0, int x1, int y1) {
    int dx = abs(x1 - x0), sx = x0 < x1 ? 1 : -1, dy = -abs(y1 - y0), sy = y0 < y1 ? 1 : -1, err = dx + dy;
    for (;;) { glVertex2i(x0, y0); if (x0 == x1 && y0 == y1) break; int e2 = 2 * err; if (e2 >= dy) { err += dy; x0 += sx; } if (e2 <= dx) { err += dx; y0 += sy; } }
}
static void midCircle(int cx, int cy, int r) {
    int x = 0, y = r, d = 1 - r;
    while (x <= y) {
        glVertex2i(cx + x, cy + y); glVertex2i(cx - x, cy + y); glVertex2i(cx + x, cy - y); glVertex2i(cx - x, cy - y);
        glVertex2i(cx + y, cy + x); glVertex2i(cx - y, cy + x); glVertex2i(cx + y, cy - x); glVertex2i(cx - y, cy - x);
        x++; if (d < 0) d += 2 * x + 1; else { y--; d += 2 * (x - y) + 1; }
    }
}

// ---------------------------------------------------------------------
//  HUD (light theme)
// ---------------------------------------------------------------------
static void text(float x, float y, const char *s, void *f = GLUT_BITMAP_HELVETICA_12) { glRasterPos2f(x, y); for (; *s; s++) glutBitmapCharacter(f, *s); }
static float textW(const char *s, void *f) { return (float)glutBitmapLength(f, (const unsigned char *)s); }
static void rect(float x0, float y0, float x1, float y1) { glBegin(GL_QUADS); glVertex2f(x0, y0); glVertex2f(x1, y0); glVertex2f(x1, y1); glVertex2f(x0, y1); glEnd(); }
static void rectLine(float x0, float y0, float x1, float y1) { glBegin(GL_LINE_LOOP); glVertex2f(x0, y0); glVertex2f(x1, y0); glVertex2f(x1, y1); glVertex2f(x0, y1); glEnd(); }

static const char *stageText() {
    static char buf[96];
    if (accState == ACC_PENDING) return "ACCIDENT ALERT - clearing the junction...";
    if (accState != ACC_RUN) return "";
    float T = accT;
    if (T < tl.impact) return "Two vehicles are heading for the junction...";
    if (T < tl.dispatch) return "COLLISION! Bystanders rush to help";
    if (T < tl.arrive) { sprintf(buf, "AMBULANCE dispatched - siren approaching (ETA %.0fs)", tl.arrive - T + 0.5f); return buf; }
    if (T < tl.walk) return "AMBULANCE ARRIVED on scene";
    if (T < tl.lift) return "Paramedics reach the injured person";
    if (T < tl.carry) return "Paramedics lift the patient onto the stretcher";
    if (T < tl.load) return "Carrying the patient to the ambulance";
    if (T < tl.depart) return "Patient secured inside ambulance";
    if (T < tl.disperse) return "Ambulance leaving for the hospital";
    if (T < tl.clear) return "Crowd dispersing, wreck being cleared";
    return "Scene cleared - traffic resuming";
}
static const char *policeText() {
    static char buf[96];
    if (accState != ACC_RUN) return "";
    float T = accT;
    if (T < tl.polDispatch) return "Police have been informed";
    if (T < tl.polArrive) { sprintf(buf, "POLICE dispatched - patrol car approaching (ETA %.0fs)", tl.polArrive - T + 0.5f); return buf; }
    if (T < tl.polOut) return "POLICE ARRIVED on scene";
    if (T < tl.polBoard) return "Police securing the scene & questioning witnesses";
    if (T < tl.polDepart) return "Police finishing the report";
    return "Police leaving the scene";
}
static void drawMiniMap() {
    const int S = 170, X0 = winW - S - 16, Y0 = 44;
    glColor4f(1, 1, 1, 0.88f); rect((float)X0 - 8, (float)Y0 - 8, (float)X0 + S + 8, (float)Y0 + S + 26);
    glColor3f(0.12f, 0.16f, 0.30f); text((float)X0, (float)Y0 + S + 8, "MINI-MAP (DDA/Bresenham/Midpoint)", GLUT_BITMAP_HELVETICA_10);
    #define MX(x) ((int)(X0 + ((x) + WORLD) / (2 * WORLD) * S))
    #define MY(z) ((int)(Y0 + (WORLD - (z)) / (2 * WORLD) * S))
    glPointSize(1.0f); glBegin(GL_POINTS);
    glColor3f(0.12f, 0.16f, 0.30f);
    bresenham(X0, Y0, X0 + S, Y0); bresenham(X0 + S, Y0, X0 + S, Y0 + S); bresenham(X0 + S, Y0 + S, X0, Y0 + S); bresenham(X0, Y0 + S, X0, Y0);
    glColor3f(0.45f, 0.48f, 0.55f);
    for (int e = -1; e <= 1; e += 2) {
        float o = e * 7.0f;
        ddaLine(MX(-WORLD), MY(o), MX(-7), MY(o)); ddaLine(MX(7), MY(o), MX(WORLD), MY(o));
        ddaLine(MX(o), MY(-WORLD), MX(o), MY(-7)); ddaLine(MX(o), MY(7), MX(o), MY(WORLD));
    }
    for (int i = 0; i < NV; i++) {
        float x, z; if (veh[i].actor && accState == ACC_RUN) { float y, d; actorPose(act[0].idx == i ? 0 : 1, x, z, y, d); } else vehXZ(veh[i].lane, veh[i].pos, x, z);
        if (fabsf(x) > WORLD || fabsf(z) > WORLD) continue;
        if (veh[i].actor && accState == ACC_RUN && accT > tl.impact) glColor3f(0.95f, 0.30f, 0.05f); else glColor3f(0.20f, 0.45f, 0.90f);
        midCircle(MX(x), MY(z), 2);
    }
    if (accState == ACC_RUN) { float ax, az; if (ambPose(accT, ax, az) && fabsf(ax) < WORLD) { if (((int)(realTime * 6)) & 1) glColor3f(0.95f, 0.1f, 0.1f); else glColor3f(0.2f, 0.3f, 1.0f); midCircle(MX(ax), MY(az), 3); } }
    if (accState == ACC_RUN) { float px, pz; if (policePose(accT, px, pz) && fabsf(px) < WORLD) { if (((int)(realTime * 7)) & 1) glColor3f(0.1f, 0.2f, 0.9f); else glColor3f(0.95f, 0.1f, 0.1f); midCircle(MX(px), MY(pz), 3); } }
    for (int i = 0; i < 8; i++) { float x, z; pedXZ(peds[i], x, z); glColor3f(0.85f, 0.2f, 0.6f); midCircle(MX(x), MY(z), 1); }
    int a = sigState(0), b = sigState(1);
    glColor3f(a == 2 ? 0.1f : (a == 1 ? 0.95f : 0.9f), a == 2 ? 0.75f : (a == 1 ? 0.7f : 0.15f), 0.1f); midCircle(MX(0), MY(0), 7);
    glColor3f(b == 2 ? 0.1f : (b == 1 ? 0.95f : 0.9f), b == 2 ? 0.75f : (b == 1 ? 0.7f : 0.15f), 0.1f); midCircle(MX(0), MY(0), 4);
    glEnd();
    #undef MX
    #undef MY
}
static void drawHUD() {
    glViewport(0, 0, winW, winH);
    glMatrixMode(GL_PROJECTION); glPushMatrix(); glLoadIdentity(); gluOrtho2D(0, winW, 0, winH);
    glMatrixMode(GL_MODELVIEW); glPushMatrix(); glLoadIdentity();
    glDisable(GL_LIGHTING); glDisable(GL_DEPTH_TEST); glDisable(GL_FOG);
    glEnable(GL_BLEND); glBlendFunc(GL_SRC_ALPHA, GL_ONE_MINUS_SRC_ALPHA);
    float top = (float)winH;

    // speech bubbles (projected from 3D)
    for (size_t i = 0; i < bubbles.size(); i++) {
        double sx, sy, sz;
        if (gluProject(bubbles[i].x, bubbles[i].y, bubbles[i].z, gMV, gPR, gVP, &sx, &sy, &sz) != GL_TRUE || sz > 1.0) continue;
        float w = textW(bubbles[i].txt, GLUT_BITMAP_HELVETICA_12) + 16, x0 = (float)sx - w / 2, y0 = (float)sy + 8;
        glColor4f(1, 1, 1, 0.95f); rect(x0, y0, x0 + w, y0 + 24);
        glBegin(GL_TRIANGLES); glVertex2f((float)sx - 6, y0); glVertex2f((float)sx + 6, y0); glVertex2f((float)sx, y0 - 9); glEnd();
        if (bubbles[i].col) glColor3f(0.85f, 0.10f, 0.10f); else glColor3f(0.20f, 0.30f, 0.60f);
        rectLine(x0, y0, x0 + w, y0 + 24); text(x0 + 8, y0 + 8, bubbles[i].txt, GLUT_BITMAP_HELVETICA_12);
    }

    // dashboard card
    glColor4f(1, 1, 1, 0.90f); rect(14, top - 262, 394, top - 14);
    glColor3f(0.25f, 0.55f, 0.95f); rect(14, top - 46, 394, top - 14);
    glColor3f(1, 1, 1); text(26, top - 36, "SMART CITY  -  3D TRAFFIC CONTROL", GLUT_BITMAP_HELVETICA_18);
    glColor3f(0.10f, 0.14f, 0.25f);
    char b[160]; int cnt = NV;
    sprintf(b, "Vehicles: %d      Accidents: %d", cnt, accidentCount); text(26, top - 70, b);
    sprintf(b, "Speed: %.1fx      Mode: %s      Weather: %s", simSpeed, isNight() ? "NIGHT" : "DAY", rainMode ? "RAIN" : "SUNNY"); text(26, top - 92, b);
    const char *sg[3] = { "RED", "YELLOW", "GREEN" };
    sprintf(b, "East-West: %s     North-South: %s", sg[sigState(0)], sg[sigState(1)]); text(26, top - 114, b);
    sprintf(b, "Pedestrians: %s", walkSignalOn() ? "WALK  (all vehicles stopped)" : "DON'T WALK"); text(26, top - 136, b);
    if (trafficJam) glColor3f(0.85f, 0.15f, 0.10f); else glColor3f(0.10f, 0.55f, 0.25f);
    text(26, top - 160, trafficJam ? "WARNING: TRAFFIC JAM DETECTED" : "Traffic: NORMAL");
    glColor3f(0.10f, 0.14f, 0.25f);
    if (accState != ACC_NONE) { glColor3f(0.85f, 0.15f, 0.10f); text(26, top - 184, stageText()); }
    else text(26, top - 184, "Road status: SAFE   (press A for accident demo)");
    if (isRainy()) { glColor3f(0.80f, 0.55f, 0.00f); text(26, top - 208, "RAIN: yellow caution lamps ON, longer yellow, slow speed"); }
    else if (isNight()) { glColor3f(0.25f, 0.30f, 0.60f); text(26, top - 208, "NIGHT MODE: street lights & headlights ON"); }
    glColor3f(0.35f, 0.38f, 0.48f);
    if (paused) text(26, top - 240, "** PAUSED **", GLUT_BITMAP_HELVETICA_18);

    // accident banner
    if (accState != ACC_NONE) {
        float cx = winW / 2.0f; int bl = ((int)(realTime * 3)) & 1;
        glColor4f(1, 0.97f, 0.85f, 0.95f); rect(cx - 250, top - 96, cx + 250, top - 18);
        glColor3f(0.85f, 0.15f, 0.10f); rectLine(cx - 250, top - 96, cx + 250, top - 18);
        glColor3f(bl ? 0.85f : 0.95f, bl ? 0.10f : 0.40f, 0.05f);
        text(cx - textW("!!  ACCIDENT  !!", GLUT_BITMAP_TIMES_ROMAN_24) / 2, top - 50, "!!  ACCIDENT  !!", GLUT_BITMAP_TIMES_ROMAN_24);
        glColor3f(0.2f, 0.2f, 0.25f); text(cx - textW(stageText(), GLUT_BITMAP_HELVETICA_12) / 2, top - 70, stageText());
        if (accState == ACC_RUN) {
            glColor3f(0.10f, 0.20f, 0.60f);
            text(cx - textW(policeText(), GLUT_BITMAP_HELVETICA_12) / 2, top - 88, policeText());
        }
    }
    // control bar
    glColor4f(1, 1, 1, 0.88f); rect(0, 0, (float)winW, 30);
    glColor3f(0.12f, 0.16f, 0.30f);
    text(14, 10, "P pause | N day/night | W rain | +/- speed | A accident | R reset | C auto-cam | arrows/mouse orbit | Z X/wheel zoom | ESC exit", GLUT_BITMAP_HELVETICA_12);

    glEnable(GL_DEPTH_TEST); glEnable(GL_LIGHTING); glDisable(GL_BLEND);
    glMatrixMode(GL_PROJECTION); glPopMatrix(); glMatrixMode(GL_MODELVIEW); glPopMatrix();
}

// ---------------------------------------------------------------------
//  display / input
// ---------------------------------------------------------------------
static void display() {
    float d = dayLevel, r = rainAmt;
    float sky[3] = { mixf(0.03f, 0.55f, d), mixf(0.05f, 0.82f, d), mixf(0.14f, 0.97f, d) };
    float gr = mixf(0.10f, 0.70f, d);
    for (int i = 0; i < 3; i++) sky[i] = mixf(sky[i], gr, r * 0.6f);
    glViewport(0, 0, winW, winH);
    glClearColor(sky[0], sky[1], sky[2], 1); glClear(GL_COLOR_BUFFER_BIT | GL_DEPTH_BUFFER_BIT);
    glMatrixMode(GL_PROJECTION); glLoadIdentity(); gluPerspective(52.0, (double)winW / winH, 0.5, 400.0);
    glMatrixMode(GL_MODELVIEW); glLoadIdentity();
    float yr = camYaw * PI / 180.0f, pr = camPitch * PI / 180.0f;
    eyeX = camTX + camDist * cosf(pr) * sinf(yr); eyeY = camDist * sinf(pr); eyeZ = camTZ + camDist * cosf(pr) * cosf(yr);
    gluLookAt(eyeX, eyeY, eyeZ, camTX, 0, camTZ, 0, 1, 0);

    drawSky();                                                                   // stars + moon (night only)

    // day: bright sun | night: dim bluish moonlight (clearly dark)
    GLfloat amb[4] = { mixf(0.17f, 0.60f, d) * (1 - 0.10f * r), mixf(0.20f, 0.60f, d) * (1 - 0.10f * r), mixf(0.34f, 0.60f, d) * (1 - 0.10f * r), 1 };
    GLfloat dif[4] = { mixf(0.18f, 0.82f, d) * (1 - 0.25f * r), mixf(0.22f, 0.80f, d) * (1 - 0.25f * r), mixf(0.40f, 0.72f, d) * (1 - 0.25f * r), 1 };
    GLfloat pos[4] = { -0.4f, 1.0f, 0.5f, 0.0f }, zero[4] = { 0, 0, 0, 1 };
    glLightModelfv(GL_LIGHT_MODEL_AMBIENT, amb); glLightfv(GL_LIGHT0, GL_AMBIENT, zero);
    glLightfv(GL_LIGHT0, GL_DIFFUSE, dif); glLightfv(GL_LIGHT0, GL_POSITION, pos);
    GLfloat fc[4] = { sky[0], sky[1], sky[2], 1 };
    glEnable(GL_FOG); glFogi(GL_FOG_MODE, GL_EXP2); glFogfv(GL_FOG_COLOR, fc); glFogf(GL_FOG_DENSITY, 0.0020f + 0.006f * r);
    glEnable(GL_LIGHTING); glEnable(GL_LIGHT0); glEnable(GL_COLOR_MATERIAL); glColorMaterial(GL_FRONT_AND_BACK, GL_AMBIENT_AND_DIFFUSE);

    drawGround();
    drawMarkings();
    if (accState == ACC_NONE) {
        drawBuildings();
        drawTrees();
        drawLights();
    }
    drawSignals();
    for (int i = 0; i < NV; i++) drawVehicle(i);
    if (accState == ACC_RUN) { drawAmbulance(accT); drawPolice(accT); }
    drawPeople(); drawAccidentExtras(); drawParticles(); drawRain();

    glGetDoublev(GL_MODELVIEW_MATRIX, gMV); glGetDoublev(GL_PROJECTION_MATRIX, gPR); glGetIntegerv(GL_VIEWPORT, gVP);
    drawHUD();
    glutSwapBuffers();
}
static void reshape(int w, int h) { winW = w; winH = h < 1 ? 1 : h; }
static float lastTick = 0;
static void timerFunc(int) {
    int now = glutGet(GLUT_ELAPSED_TIME);
    float dt = (now - lastTick) / 1000.0f; lastTick = (float)now;
    stepSim(fminf(dt, 0.05f));
    glutPostRedisplay(); glutTimerFunc(16, timerFunc, 0);
}
static void camTouched() { camUserOverride = true; }
static void keyboard(unsigned char k, int, int) {
    switch (k) {
    case 27: exit(0); break;
    case 'p': case 'P':
        paused = !paused;
        if (paused) audioStop(); else if (accState == ACC_RUN) audioStart(accT);
        break;
    case 'n': case 'N': nightMode = !nightMode; break;
    case 'w': case 'W': rainMode = !rainMode; break;
    case '+': case '=': simSpeed = clampf(simSpeed + 0.25f, 0.5f, 3.0f); break;
    case '-': case '_': simSpeed = clampf(simSpeed - 0.25f, 0.5f, 3.0f); break;
    case 'a': case 'A': startAccident(); break;
    case 'r': case 'R': resetSim(); break;
    case 'c': case 'C': autoCam = !autoCam; break;
    case 'z': case 'Z': dDist = clampf(dDist - 3, 14, 140); camTouched(); break;
    case 'x': case 'X': dDist = clampf(dDist + 3, 14, 140); camTouched(); break;
    case '1': dYaw = 18; dPitch = 34; dDist = 52; dTX = 0; dTZ = 0; camTouched(); break;
    case '2': dYaw = 0;  dPitch = 88; dDist = 95; dTX = 0; dTZ = 0; camTouched(); break;
    case '3': dYaw = 30; dPitch = 11; dDist = 30; dTX = 0; dTZ = 0; camTouched(); break;
    }
}
static void special(int k, int, int) {
    if (k == GLUT_KEY_LEFT) dYaw -= 5;
    if (k == GLUT_KEY_RIGHT) dYaw += 5;
    if (k == GLUT_KEY_UP) dPitch = clampf(dPitch + 3, 6, 88);
    if (k == GLUT_KEY_DOWN) dPitch = clampf(dPitch - 3, 6, 88);
    camTouched();
}
static void mouse(int b, int s, int x, int y) { if (b == GLUT_LEFT_BUTTON) { dragging = (s == GLUT_DOWN); lastX = x; lastY = y; } }
static void motion(int x, int y) {
    if (!dragging) return;
    dYaw -= (x - lastX) * 0.4f; dPitch = clampf(dPitch + (y - lastY) * 0.3f, 6, 88); lastX = x; lastY = y; camTouched();
}
static void mouseWheel(int, int dir, int, int) { dDist = clampf(dDist - dir * 3.0f, 14, 140); camTouched(); }

int main(int argc, char **argv) {
    srand((unsigned)time(NULL));
    for (int i = 0; i < NRAIN; i++) { rainX[i] = frand(-45, 45); rainY[i] = frand(0, 40); rainZ[i] = frand(-45, 45); }
    for (int i = 0; i < NSTAR; i++) {                         // random stars on the upper hemisphere
        float a = frand(0, 2 * PI), h = frand(0.08f, 1.0f), rr = sqrtf(1 - h * h);
        starV[i][0] = rr * cosf(a); starV[i][1] = h; starV[i][2] = rr * sinf(a); starV[i][3] = frand(0, 6);
    }
    initCity(); resetSim();
    glutInit(&argc, argv);
    glutInitDisplayMode(GLUT_DOUBLE | GLUT_RGB | GLUT_DEPTH);
    glutInitWindowSize(winW, winH); glutInitWindowPosition(40, 30);
    glutCreateWindow("Smart City Traffic Management System - 3D");
    gQ = gluNewQuadric(); gluQuadricNormals(gQ, GLU_SMOOTH);
    glEnable(GL_DEPTH_TEST); glEnable(GL_NORMALIZE); glShadeModel(GL_SMOOTH);
    glDisable(GL_CULL_FACE);
    glutDisplayFunc(display); glutReshapeFunc(reshape);
    glutKeyboardFunc(keyboard); glutSpecialFunc(special); glutMouseFunc(mouse); glutMotionFunc(motion); glutMouseWheelFunc(mouseWheel);
    lastTick = (float)glutGet(GLUT_ELAPSED_TIME);
    glutTimerFunc(16, timerFunc, 0);
    glutMainLoop();
    return 0;
}
