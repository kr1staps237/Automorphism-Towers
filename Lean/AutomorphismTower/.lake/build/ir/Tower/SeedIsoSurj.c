// Lean compiler output
// Module: Tower.SeedIsoSurj
// Imports: Init Tower.SeedIsoAction
#include <lean/lean.h>
#if defined(__clang__)
#pragma clang diagnostic ignored "-Wunused-parameter"
#pragma clang diagnostic ignored "-Wunused-label"
#elif defined(__GNUC__) && !defined(__CLANG__)
#pragma GCC diagnostic ignored "-Wunused-parameter"
#pragma GCC diagnostic ignored "-Wunused-label"
#pragma GCC diagnostic ignored "-Wunused-but-set-variable"
#endif
#ifdef __cplusplus
extern "C" {
#endif
static lean_object* l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_horProj___lam__0___closed__5;
LEAN_EXPORT lean_object* l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_fromChar(lean_object*);
lean_object* l_Tower_Start_zz(lean_object*);
lean_object* l_ZMod_commRing(lean_object*);
LEAN_EXPORT lean_object* l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_horProj___lam__0(lean_object*, lean_object*, lean_object*);
static lean_object* l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_shearFn___closed__0;
LEAN_EXPORT lean_object* l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_shearFn(lean_object*, lean_object*);
static lean_object* l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_horProj___lam__0___closed__2;
static lean_object* l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_horProj___lam__0___closed__4;
lean_object* l_CommRing_toNonUnitalCommRing___redArg(lean_object*);
lean_object* l_NonUnitalNonAssocCommRing_toNonUnitalNonAssocCommSemiring___redArg(lean_object*);
lean_object* l_NonUnitalNonAssocSemiring_toMulZeroClass___redArg(lean_object*);
lean_object* l_Tower_Seed_mul(lean_object*, lean_object*);
static lean_object* l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_horProj___lam__0___closed__1;
LEAN_EXPORT lean_object* l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_horProj(lean_object*);
LEAN_EXPORT lean_object* l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_endProj(lean_object*);
lean_object* l_Multiplicative_toAdd(lean_object*);
lean_object* l_Multiplicative_ofAdd(lean_object*);
static lean_object* l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_horProj___lam__0___closed__0;
static lean_object* l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_horProj___lam__0___closed__3;
LEAN_EXPORT lean_object* l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_endProj___lam__0(lean_object*, lean_object*, lean_object*);
static lean_object* _init_l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_horProj___lam__0___closed__0() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = lean_unsigned_to_nat(2u);
x_2 = l_ZMod_commRing(x_1);
return x_2;
}
}
static lean_object* _init_l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_horProj___lam__0___closed__1() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_horProj___lam__0___closed__0;
x_2 = l_CommRing_toNonUnitalCommRing___redArg(x_1);
return x_2;
}
}
static lean_object* _init_l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_horProj___lam__0___closed__2() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_horProj___lam__0___closed__1;
x_2 = l_NonUnitalNonAssocCommRing_toNonUnitalNonAssocCommSemiring___redArg(x_1);
return x_2;
}
}
static lean_object* _init_l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_horProj___lam__0___closed__3() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_horProj___lam__0___closed__2;
x_2 = l_NonUnitalNonAssocSemiring_toMulZeroClass___redArg(x_1);
return x_2;
}
}
static lean_object* _init_l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_horProj___lam__0___closed__4() {
_start:
{
lean_object* x_1; 
x_1 = l_Multiplicative_ofAdd(lean_box(0));
return x_1;
}
}
static lean_object* _init_l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_horProj___lam__0___closed__5() {
_start:
{
lean_object* x_1; 
x_1 = l_Multiplicative_toAdd(lean_box(0));
return x_1;
}
}
LEAN_EXPORT lean_object* l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_horProj___lam__0(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; uint8_t x_10; 
x_4 = l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_horProj___lam__0___closed__3;
x_5 = lean_ctor_get(x_4, 1);
lean_inc(x_5);
x_6 = l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_horProj___lam__0___closed__4;
x_7 = lean_ctor_get(x_6, 0);
lean_inc(x_7);
x_8 = lean_ctor_get(x_1, 0);
lean_inc(x_8);
lean_dec_ref(x_1);
x_9 = l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_horProj___lam__0___closed__5;
x_10 = !lean_is_exclusive(x_9);
if (x_10 == 0)
{
lean_object* x_11; lean_object* x_12; lean_object* x_13; lean_object* x_14; lean_object* x_15; lean_object* x_16; lean_object* x_17; 
x_11 = lean_ctor_get(x_9, 0);
x_12 = lean_ctor_get(x_9, 1);
lean_dec(x_12);
lean_ctor_set(x_9, 1, x_5);
lean_ctor_set(x_9, 0, x_2);
x_13 = lean_apply_1(x_7, x_9);
x_14 = lean_apply_1(x_8, x_13);
x_15 = lean_apply_1(x_11, x_14);
x_16 = lean_ctor_get(x_15, 0);
lean_inc(x_16);
lean_dec_ref(x_15);
x_17 = lean_apply_1(x_16, x_3);
return x_17;
}
else
{
lean_object* x_18; lean_object* x_19; lean_object* x_20; lean_object* x_21; lean_object* x_22; lean_object* x_23; lean_object* x_24; 
x_18 = lean_ctor_get(x_9, 0);
lean_inc(x_18);
lean_dec(x_9);
x_19 = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(x_19, 0, x_2);
lean_ctor_set(x_19, 1, x_5);
x_20 = lean_apply_1(x_7, x_19);
x_21 = lean_apply_1(x_8, x_20);
x_22 = lean_apply_1(x_18, x_21);
x_23 = lean_ctor_get(x_22, 0);
lean_inc(x_23);
lean_dec_ref(x_22);
x_24 = lean_apply_1(x_23, x_3);
return x_24;
}
}
}
LEAN_EXPORT lean_object* l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_horProj(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = lean_alloc_closure((void*)(l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_horProj___lam__0), 3, 1);
lean_closure_set(x_2, 0, x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_endProj___lam__0(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; uint8_t x_8; 
x_4 = l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_horProj___lam__0___closed__4;
x_5 = lean_ctor_get(x_4, 0);
lean_inc(x_5);
x_6 = lean_ctor_get(x_1, 0);
lean_inc(x_6);
lean_dec_ref(x_1);
x_7 = l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_horProj___lam__0___closed__5;
x_8 = !lean_is_exclusive(x_7);
if (x_8 == 0)
{
lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; lean_object* x_13; lean_object* x_14; 
x_9 = lean_ctor_get(x_7, 0);
x_10 = lean_ctor_get(x_7, 1);
lean_dec(x_10);
lean_ctor_set(x_7, 1, x_2);
lean_ctor_set(x_7, 0, x_3);
x_11 = lean_apply_1(x_5, x_7);
x_12 = lean_apply_1(x_6, x_11);
x_13 = lean_apply_1(x_9, x_12);
x_14 = lean_ctor_get(x_13, 1);
lean_inc(x_14);
lean_dec_ref(x_13);
return x_14;
}
else
{
lean_object* x_15; lean_object* x_16; lean_object* x_17; lean_object* x_18; lean_object* x_19; lean_object* x_20; 
x_15 = lean_ctor_get(x_7, 0);
lean_inc(x_15);
lean_dec(x_7);
x_16 = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(x_16, 0, x_3);
lean_ctor_set(x_16, 1, x_2);
x_17 = lean_apply_1(x_5, x_16);
x_18 = lean_apply_1(x_6, x_17);
x_19 = lean_apply_1(x_15, x_18);
x_20 = lean_ctor_get(x_19, 1);
lean_inc(x_20);
lean_dec_ref(x_19);
return x_20;
}
}
}
LEAN_EXPORT lean_object* l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_endProj(lean_object* x_1) {
_start:
{
lean_object* x_2; lean_object* x_3; lean_object* x_4; 
x_2 = l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_horProj___lam__0___closed__3;
x_3 = lean_ctor_get(x_2, 1);
lean_inc(x_3);
x_4 = lean_alloc_closure((void*)(l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_endProj___lam__0), 3, 2);
lean_closure_set(x_4, 0, x_1);
lean_closure_set(x_4, 1, x_3);
return x_4;
}
}
static lean_object* _init_l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_shearFn___closed__0() {
_start:
{
lean_object* x_1; 
x_1 = l_Multiplicative_toAdd(lean_box(0));
return x_1;
}
}
LEAN_EXPORT lean_object* l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_shearFn(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; 
x_3 = l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_shearFn___closed__0;
x_4 = lean_ctor_get(x_3, 0);
lean_inc(x_4);
lean_inc(x_2);
x_5 = lean_apply_1(x_1, x_2);
x_6 = lean_apply_1(x_4, x_5);
x_7 = l_Tower_Start_zz(x_6);
lean_dec(x_6);
x_8 = l_Tower_Seed_mul(x_2, x_7);
lean_dec(x_7);
lean_dec(x_2);
return x_8;
}
}
LEAN_EXPORT lean_object* l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_fromChar(lean_object* x_1) {
_start:
{
lean_object* x_2; lean_object* x_3; 
x_2 = lean_alloc_closure((void*)(l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_shearFn), 2, 1);
lean_closure_set(x_2, 0, x_1);
lean_inc_ref(x_2);
x_3 = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(x_3, 0, x_2);
lean_ctor_set(x_3, 1, x_2);
return x_3;
}
}
lean_object* initialize_Init(uint8_t builtin, lean_object*);
lean_object* initialize_Tower_SeedIsoAction(uint8_t builtin, lean_object*);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Tower_SeedIsoSurj(uint8_t builtin, lean_object* w) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Tower_SeedIsoAction(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_horProj___lam__0___closed__0 = _init_l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_horProj___lam__0___closed__0();
lean_mark_persistent(l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_horProj___lam__0___closed__0);
l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_horProj___lam__0___closed__1 = _init_l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_horProj___lam__0___closed__1();
lean_mark_persistent(l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_horProj___lam__0___closed__1);
l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_horProj___lam__0___closed__2 = _init_l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_horProj___lam__0___closed__2();
lean_mark_persistent(l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_horProj___lam__0___closed__2);
l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_horProj___lam__0___closed__3 = _init_l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_horProj___lam__0___closed__3();
lean_mark_persistent(l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_horProj___lam__0___closed__3);
l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_horProj___lam__0___closed__4 = _init_l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_horProj___lam__0___closed__4();
lean_mark_persistent(l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_horProj___lam__0___closed__4);
l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_horProj___lam__0___closed__5 = _init_l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_horProj___lam__0___closed__5();
lean_mark_persistent(l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_horProj___lam__0___closed__5);
l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_shearFn___closed__0 = _init_l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_shearFn___closed__0();
lean_mark_persistent(l___private_Tower_SeedIsoSurj_0__Tower_SeedIso_shearFn___closed__0);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
