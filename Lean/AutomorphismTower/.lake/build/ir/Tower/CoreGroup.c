// Lean compiler output
// Module: Tower.CoreGroup
// Imports: Init Tower.SeedGroup Mathlib.Data.ZMod.Basic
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
LEAN_EXPORT lean_object* l_Tower_XGroup_toStab;
lean_object* l_Tower_Core_inv(lean_object*);
LEAN_EXPORT lean_object* l_Tower_XGroup_flag___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Tower_autStab___boxed(lean_object*, lean_object*, lean_object*);
static lean_object* l_Tower_XGroup_flag___closed__2;
lean_object* l_ZMod_commRing(lean_object*);
LEAN_EXPORT lean_object* l_Tower_XGroup_action___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_autStab(lean_object*, lean_object*, lean_object*);
static lean_object* l_Tower_XGroup_flag___closed__1;
uint8_t l_ZMod_decidableEq(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_XGroup_de;
lean_object* l_Tower_Core_act(lean_object*, uint8_t, lean_object*);
lean_object* l_Ring_toAddGroupWithOne___redArg(lean_object*);
lean_object* l_BitVec_ofNat(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_XGroup_action___lam__1(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_XGroup_action___lam__0(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_XGroup_action___lam__0___boxed(lean_object*, lean_object*, lean_object*);
lean_object* l_Multiplicative_toAdd(lean_object*);
static lean_object* l_Tower_XGroup_de___closed__0;
LEAN_EXPORT lean_object* l_Tower_XGroup_action(lean_object*, lean_object*);
LEAN_EXPORT uint8_t l_Tower_XGroup_flag(lean_object*);
LEAN_EXPORT lean_object* l_Tower_autStab___at___Tower_XGroup_toStab_spec__0(lean_object*);
LEAN_EXPORT lean_object* l_Tower_XGroup_toStab___lam__0(lean_object*);
static lean_object* l_Tower_XGroup_flag___closed__0;
LEAN_EXPORT lean_object* l_Tower_autStab(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; 
x_4 = lean_box(0);
return x_4;
}
}
LEAN_EXPORT lean_object* l_Tower_autStab___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; 
x_4 = l_Tower_autStab(x_1, x_2, x_3);
lean_dec_ref(x_2);
return x_4;
}
}
static lean_object* _init_l_Tower_XGroup_flag___closed__0() {
_start:
{
lean_object* x_1; 
x_1 = l_Multiplicative_toAdd(lean_box(0));
return x_1;
}
}
static lean_object* _init_l_Tower_XGroup_flag___closed__1() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = lean_unsigned_to_nat(2u);
x_2 = l_ZMod_commRing(x_1);
return x_2;
}
}
static lean_object* _init_l_Tower_XGroup_flag___closed__2() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = l_Tower_XGroup_flag___closed__1;
x_2 = l_Ring_toAddGroupWithOne___redArg(x_1);
return x_2;
}
}
LEAN_EXPORT uint8_t l_Tower_XGroup_flag(lean_object* x_1) {
_start:
{
lean_object* x_2; lean_object* x_3; lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; uint8_t x_9; 
x_2 = l_Tower_XGroup_flag___closed__0;
x_3 = lean_ctor_get(x_2, 0);
lean_inc(x_3);
x_4 = lean_unsigned_to_nat(2u);
x_5 = l_Tower_XGroup_flag___closed__2;
x_6 = lean_ctor_get(x_5, 1);
lean_inc_ref(x_6);
x_7 = lean_ctor_get(x_6, 2);
lean_inc(x_7);
lean_dec_ref(x_6);
x_8 = lean_apply_1(x_3, x_1);
x_9 = l_ZMod_decidableEq(x_4, x_8, x_7);
lean_dec(x_7);
lean_dec(x_8);
return x_9;
}
}
LEAN_EXPORT lean_object* l_Tower_XGroup_flag___boxed(lean_object* x_1) {
_start:
{
uint8_t x_2; lean_object* x_3; 
x_2 = l_Tower_XGroup_flag(x_1);
x_3 = lean_box(x_2);
return x_3;
}
}
LEAN_EXPORT lean_object* l_Tower_XGroup_action___lam__0(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
uint8_t x_4; lean_object* x_5; 
x_4 = l_Tower_XGroup_flag(x_1);
x_5 = l_Tower_Core_act(x_2, x_4, x_3);
return x_5;
}
}
LEAN_EXPORT lean_object* l_Tower_XGroup_action___lam__1(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; uint8_t x_5; lean_object* x_6; 
x_4 = l_Tower_Core_inv(x_1);
x_5 = l_Tower_XGroup_flag(x_2);
x_6 = l_Tower_Core_act(x_4, x_5, x_3);
lean_dec(x_4);
return x_6;
}
}
LEAN_EXPORT lean_object* l_Tower_XGroup_action(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; lean_object* x_4; lean_object* x_5; 
lean_inc(x_1);
lean_inc(x_2);
x_3 = lean_alloc_closure((void*)(l_Tower_XGroup_action___lam__0___boxed), 3, 2);
lean_closure_set(x_3, 0, x_2);
lean_closure_set(x_3, 1, x_1);
x_4 = lean_alloc_closure((void*)(l_Tower_XGroup_action___lam__1___boxed), 3, 2);
lean_closure_set(x_4, 0, x_1);
lean_closure_set(x_4, 1, x_2);
x_5 = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(x_5, 0, x_3);
lean_ctor_set(x_5, 1, x_4);
return x_5;
}
}
LEAN_EXPORT lean_object* l_Tower_XGroup_action___lam__0___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; 
x_4 = l_Tower_XGroup_action___lam__0(x_1, x_2, x_3);
lean_dec(x_3);
lean_dec(x_2);
return x_4;
}
}
LEAN_EXPORT lean_object* l_Tower_XGroup_action___lam__1___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; 
x_4 = l_Tower_XGroup_action___lam__1(x_1, x_2, x_3);
lean_dec(x_3);
lean_dec(x_1);
return x_4;
}
}
LEAN_EXPORT lean_object* l_Tower_autStab___at___Tower_XGroup_toStab_spec__0(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = lean_box(0);
return x_2;
}
}
LEAN_EXPORT lean_object* l_Tower_XGroup_toStab___lam__0(lean_object* x_1) {
_start:
{
lean_object* x_2; lean_object* x_3; lean_object* x_4; 
x_2 = lean_ctor_get(x_1, 0);
lean_inc(x_2);
x_3 = lean_ctor_get(x_1, 1);
lean_inc(x_3);
lean_dec_ref(x_1);
x_4 = l_Tower_XGroup_action(x_2, x_3);
return x_4;
}
}
static lean_object* _init_l_Tower_XGroup_toStab() {
_start:
{
lean_object* x_1; 
x_1 = lean_alloc_closure((void*)(l_Tower_XGroup_toStab___lam__0), 1, 0);
return x_1;
}
}
static lean_object* _init_l_Tower_XGroup_de___closed__0() {
_start:
{
lean_object* x_1; lean_object* x_2; lean_object* x_3; 
x_1 = lean_unsigned_to_nat(24u);
x_2 = lean_unsigned_to_nat(6u);
x_3 = l_BitVec_ofNat(x_2, x_1);
return x_3;
}
}
static lean_object* _init_l_Tower_XGroup_de() {
_start:
{
lean_object* x_1; 
x_1 = l_Tower_XGroup_de___closed__0;
return x_1;
}
}
lean_object* initialize_Init(uint8_t builtin, lean_object*);
lean_object* initialize_Tower_SeedGroup(uint8_t builtin, lean_object*);
lean_object* initialize_Mathlib_Data_ZMod_Basic(uint8_t builtin, lean_object*);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Tower_CoreGroup(uint8_t builtin, lean_object* w) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Tower_SeedGroup(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Mathlib_Data_ZMod_Basic(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Tower_XGroup_flag___closed__0 = _init_l_Tower_XGroup_flag___closed__0();
lean_mark_persistent(l_Tower_XGroup_flag___closed__0);
l_Tower_XGroup_flag___closed__1 = _init_l_Tower_XGroup_flag___closed__1();
lean_mark_persistent(l_Tower_XGroup_flag___closed__1);
l_Tower_XGroup_flag___closed__2 = _init_l_Tower_XGroup_flag___closed__2();
lean_mark_persistent(l_Tower_XGroup_flag___closed__2);
l_Tower_XGroup_toStab = _init_l_Tower_XGroup_toStab();
lean_mark_persistent(l_Tower_XGroup_toStab);
l_Tower_XGroup_de___closed__0 = _init_l_Tower_XGroup_de___closed__0();
lean_mark_persistent(l_Tower_XGroup_de___closed__0);
l_Tower_XGroup_de = _init_l_Tower_XGroup_de();
lean_mark_persistent(l_Tower_XGroup_de);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
