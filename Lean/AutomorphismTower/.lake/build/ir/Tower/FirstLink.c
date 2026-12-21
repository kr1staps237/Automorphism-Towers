// Lean compiler output
// Module: Tower.FirstLink
// Imports: Init Tower.Link Tower.SeedIso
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
LEAN_EXPORT lean_object* l_Tower_Aux_Initial_stabilizer;
LEAN_EXPORT lean_object* l_Tower_Model_stabilizer___at___Tower_Aux_Initial_stabilizer_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Aux_Initial_sides___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Aux_Initial_mapPlane___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Aux_Initial_mapPlane;
LEAN_EXPORT lean_object* l_Tower_Aux_Initial_sides___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Aux_Initial_stabilizer___lam__0___boxed(lean_object*);
static lean_object* l_MulEquiv_refl___at___Tower_Aux_trivialY_spec__0___closed__0;
LEAN_EXPORT lean_object* l_Tower_Aux_Initial_sides___lam__2(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Aux_Initial_stabilizer___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Model_stabilizer___at___Tower_Aux_Initial_stabilizer_spec__0___boxed(lean_object*);
lean_object* l_Tower_Aux_markD___lam__0(lean_object*);
lean_object* lean_nat_mod(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Aux_trivialY___lam__1(lean_object*);
static lean_object* l_Tower_Aux_Initial_sides___lam__0___closed__0;
LEAN_EXPORT lean_object* l_MulEquiv_refl___at___Tower_Aux_trivialY_spec__0;
LEAN_EXPORT lean_object* l_Tower_Aux_Initial_sides___lam__1___boxed(lean_object*, lean_object*);
lean_object* l_Equiv_refl(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Aux_Initial_sides;
LEAN_EXPORT lean_object* l_Tower_Aux_trivialY;
LEAN_EXPORT lean_object* l_Tower_Aux_trivialY___lam__0(lean_object*);
static lean_object* _init_l_MulEquiv_refl___at___Tower_Aux_trivialY_spec__0___closed__0() {
_start:
{
lean_object* x_1; 
x_1 = l_Equiv_refl(lean_box(0));
return x_1;
}
}
static lean_object* _init_l_MulEquiv_refl___at___Tower_Aux_trivialY_spec__0() {
_start:
{
lean_object* x_1; 
x_1 = l_MulEquiv_refl___at___Tower_Aux_trivialY_spec__0___closed__0;
return x_1;
}
}
LEAN_EXPORT lean_object* l_Tower_Aux_trivialY___lam__0(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = lean_box(0);
return x_2;
}
}
LEAN_EXPORT lean_object* l_Tower_Aux_trivialY___lam__1(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = l_MulEquiv_refl___at___Tower_Aux_trivialY_spec__0;
return x_2;
}
}
static lean_object* _init_l_Tower_Aux_trivialY() {
_start:
{
lean_object* x_1; lean_object* x_2; lean_object* x_3; 
x_1 = lean_alloc_closure((void*)(l_Tower_Aux_trivialY___lam__0), 1, 0);
x_2 = lean_alloc_closure((void*)(l_Tower_Aux_trivialY___lam__1), 1, 0);
x_3 = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(x_3, 0, x_2);
lean_ctor_set(x_3, 1, x_1);
return x_3;
}
}
LEAN_EXPORT lean_object* l_Tower_Aux_Initial_mapPlane___lam__0(lean_object* x_1) {
_start:
{
lean_object* x_2; lean_object* x_3; 
x_2 = lean_ctor_get(x_1, 0);
lean_inc(x_2);
lean_dec_ref(x_1);
x_3 = l_Tower_Aux_markD___lam__0(x_2);
return x_3;
}
}
static lean_object* _init_l_Tower_Aux_Initial_mapPlane() {
_start:
{
lean_object* x_1; 
x_1 = lean_alloc_closure((void*)(l_Tower_Aux_Initial_mapPlane___lam__0), 1, 0);
return x_1;
}
}
LEAN_EXPORT lean_object* l_Tower_Model_stabilizer___at___Tower_Aux_Initial_stabilizer_spec__0(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = lean_box(0);
return x_2;
}
}
LEAN_EXPORT lean_object* l_Tower_Aux_Initial_stabilizer___lam__0(lean_object* x_1) {
_start:
{
lean_inc_ref(x_1);
return x_1;
}
}
static lean_object* _init_l_Tower_Aux_Initial_stabilizer() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = lean_alloc_closure((void*)(l_Tower_Aux_Initial_stabilizer___lam__0___boxed), 1, 0);
lean_inc_ref(x_1);
x_2 = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(x_2, 0, x_1);
lean_ctor_set(x_2, 1, x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_Tower_Model_stabilizer___at___Tower_Aux_Initial_stabilizer_spec__0___boxed(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = l_Tower_Model_stabilizer___at___Tower_Aux_Initial_stabilizer_spec__0(x_1);
lean_dec_ref(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_Tower_Aux_Initial_stabilizer___lam__0___boxed(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = l_Tower_Aux_Initial_stabilizer___lam__0(x_1);
lean_dec_ref(x_1);
return x_2;
}
}
static lean_object* _init_l_Tower_Aux_Initial_sides___lam__0___closed__0() {
_start:
{
lean_object* x_1; lean_object* x_2; lean_object* x_3; 
x_1 = lean_unsigned_to_nat(1u);
x_2 = lean_unsigned_to_nat(0u);
x_3 = lean_nat_mod(x_2, x_1);
return x_3;
}
}
LEAN_EXPORT lean_object* l_Tower_Aux_Initial_sides___lam__0(lean_object* x_1) {
_start:
{
lean_object* x_2; lean_object* x_3; uint8_t x_4; 
x_2 = lean_ctor_get(x_1, 0);
lean_inc(x_2);
x_3 = lean_ctor_get(x_1, 1);
lean_inc(x_3);
lean_dec_ref(x_1);
x_4 = !lean_is_exclusive(x_2);
if (x_4 == 0)
{
lean_object* x_5; lean_object* x_6; lean_object* x_7; 
x_5 = lean_ctor_get(x_2, 1);
lean_dec(x_5);
x_6 = l_Tower_Aux_Initial_sides___lam__0___closed__0;
x_7 = lean_apply_1(x_3, x_6);
lean_ctor_set(x_2, 1, x_7);
return x_2;
}
else
{
lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; 
x_8 = lean_ctor_get(x_2, 0);
lean_inc(x_8);
lean_dec(x_2);
x_9 = l_Tower_Aux_Initial_sides___lam__0___closed__0;
x_10 = lean_apply_1(x_3, x_9);
x_11 = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(x_11, 0, x_8);
lean_ctor_set(x_11, 1, x_10);
return x_11;
}
}
}
LEAN_EXPORT lean_object* l_Tower_Aux_Initial_sides___lam__1(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_inc(x_1);
return x_1;
}
}
LEAN_EXPORT lean_object* l_Tower_Aux_Initial_sides___lam__2(lean_object* x_1) {
_start:
{
uint8_t x_2; 
x_2 = !lean_is_exclusive(x_1);
if (x_2 == 0)
{
lean_object* x_3; lean_object* x_4; lean_object* x_5; lean_object* x_6; 
x_3 = lean_ctor_get(x_1, 1);
x_4 = lean_alloc_closure((void*)(l_Tower_Aux_Initial_sides___lam__1___boxed), 2, 1);
lean_closure_set(x_4, 0, x_3);
x_5 = lean_box(0);
lean_ctor_set(x_1, 1, x_5);
x_6 = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(x_6, 0, x_1);
lean_ctor_set(x_6, 1, x_4);
return x_6;
}
else
{
lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; 
x_7 = lean_ctor_get(x_1, 0);
x_8 = lean_ctor_get(x_1, 1);
lean_inc(x_8);
lean_inc(x_7);
lean_dec(x_1);
x_9 = lean_alloc_closure((void*)(l_Tower_Aux_Initial_sides___lam__1___boxed), 2, 1);
lean_closure_set(x_9, 0, x_8);
x_10 = lean_box(0);
x_11 = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(x_11, 0, x_7);
lean_ctor_set(x_11, 1, x_10);
x_12 = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(x_12, 0, x_11);
lean_ctor_set(x_12, 1, x_9);
return x_12;
}
}
}
static lean_object* _init_l_Tower_Aux_Initial_sides() {
_start:
{
lean_object* x_1; lean_object* x_2; lean_object* x_3; 
x_1 = lean_alloc_closure((void*)(l_Tower_Aux_Initial_sides___lam__0), 1, 0);
x_2 = lean_alloc_closure((void*)(l_Tower_Aux_Initial_sides___lam__2), 1, 0);
x_3 = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(x_3, 0, x_2);
lean_ctor_set(x_3, 1, x_1);
return x_3;
}
}
LEAN_EXPORT lean_object* l_Tower_Aux_Initial_sides___lam__1___boxed(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = l_Tower_Aux_Initial_sides___lam__1(x_1, x_2);
lean_dec(x_2);
lean_dec(x_1);
return x_3;
}
}
lean_object* initialize_Init(uint8_t builtin, lean_object*);
lean_object* initialize_Tower_Link(uint8_t builtin, lean_object*);
lean_object* initialize_Tower_SeedIso(uint8_t builtin, lean_object*);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Tower_FirstLink(uint8_t builtin, lean_object* w) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Tower_Link(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Tower_SeedIso(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_MulEquiv_refl___at___Tower_Aux_trivialY_spec__0___closed__0 = _init_l_MulEquiv_refl___at___Tower_Aux_trivialY_spec__0___closed__0();
lean_mark_persistent(l_MulEquiv_refl___at___Tower_Aux_trivialY_spec__0___closed__0);
l_MulEquiv_refl___at___Tower_Aux_trivialY_spec__0 = _init_l_MulEquiv_refl___at___Tower_Aux_trivialY_spec__0();
lean_mark_persistent(l_MulEquiv_refl___at___Tower_Aux_trivialY_spec__0);
l_Tower_Aux_trivialY = _init_l_Tower_Aux_trivialY();
lean_mark_persistent(l_Tower_Aux_trivialY);
l_Tower_Aux_Initial_mapPlane = _init_l_Tower_Aux_Initial_mapPlane();
lean_mark_persistent(l_Tower_Aux_Initial_mapPlane);
l_Tower_Aux_Initial_stabilizer = _init_l_Tower_Aux_Initial_stabilizer();
lean_mark_persistent(l_Tower_Aux_Initial_stabilizer);
l_Tower_Aux_Initial_sides___lam__0___closed__0 = _init_l_Tower_Aux_Initial_sides___lam__0___closed__0();
lean_mark_persistent(l_Tower_Aux_Initial_sides___lam__0___closed__0);
l_Tower_Aux_Initial_sides = _init_l_Tower_Aux_Initial_sides();
lean_mark_persistent(l_Tower_Aux_Initial_sides);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
