// Lean compiler output
// Module: Tower.Conjugation
// Imports: Init Tower.Extend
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
LEAN_EXPORT lean_object* l_Tower_Extend_innerL___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ZMod_commRing(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Extend_innerL___redArg(lean_object*, lean_object*, lean_object*);
static lean_object* l_Tower_Extend_horizontal___closed__1;
lean_object* l_CommRing_toNonUnitalCommRing___redArg(lean_object*);
lean_object* l_NonUnitalNonAssocCommRing_toNonUnitalNonAssocCommSemiring___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Extend_horizontal___lam__0(lean_object*, lean_object*);
lean_object* l_NonUnitalNonAssocSemiring_toMulZeroClass___redArg(lean_object*);
static lean_object* l_Tower_Extend_horizontal___lam__0___closed__1;
lean_object* l_MulAut_conj___redArg(lean_object*);
static lean_object* l_Tower_Extend_horizontal___closed__0;
lean_object* l_Multiplicative_toAdd(lean_object*);
lean_object* l_Multiplicative_ofAdd(lean_object*);
static lean_object* l_Tower_Extend_horizontal___lam__0___closed__0;
LEAN_EXPORT lean_object* l_Tower_Extend_innerL(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Extend_innerL___redArg___boxed(lean_object*, lean_object*, lean_object*);
static lean_object* l_Tower_Extend_horizontal___closed__2;
LEAN_EXPORT lean_object* l_Tower_Extend_horizontal(lean_object*);
static lean_object* l_Tower_Extend_horizontal___closed__3;
static lean_object* _init_l_Tower_Extend_horizontal___lam__0___closed__0() {
_start:
{
lean_object* x_1; 
x_1 = l_Multiplicative_toAdd(lean_box(0));
return x_1;
}
}
static lean_object* _init_l_Tower_Extend_horizontal___lam__0___closed__1() {
_start:
{
lean_object* x_1; 
x_1 = l_Multiplicative_ofAdd(lean_box(0));
return x_1;
}
}
LEAN_EXPORT lean_object* l_Tower_Extend_horizontal___lam__0(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; lean_object* x_4; lean_object* x_5; uint8_t x_6; 
x_3 = l_Tower_Extend_horizontal___lam__0___closed__0;
x_4 = lean_ctor_get(x_3, 0);
lean_inc(x_4);
x_5 = l_Tower_Extend_horizontal___lam__0___closed__1;
x_6 = !lean_is_exclusive(x_5);
if (x_6 == 0)
{
lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; 
x_7 = lean_ctor_get(x_5, 0);
x_8 = lean_ctor_get(x_5, 1);
lean_dec(x_8);
x_9 = lean_apply_1(x_4, x_2);
lean_ctor_set(x_5, 1, x_1);
lean_ctor_set(x_5, 0, x_9);
x_10 = lean_apply_1(x_7, x_5);
return x_10;
}
else
{
lean_object* x_11; lean_object* x_12; lean_object* x_13; lean_object* x_14; 
x_11 = lean_ctor_get(x_5, 0);
lean_inc(x_11);
lean_dec(x_5);
x_12 = lean_apply_1(x_4, x_2);
x_13 = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(x_13, 0, x_12);
lean_ctor_set(x_13, 1, x_1);
x_14 = lean_apply_1(x_11, x_13);
return x_14;
}
}
}
static lean_object* _init_l_Tower_Extend_horizontal___closed__0() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = lean_unsigned_to_nat(2u);
x_2 = l_ZMod_commRing(x_1);
return x_2;
}
}
static lean_object* _init_l_Tower_Extend_horizontal___closed__1() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = l_Tower_Extend_horizontal___closed__0;
x_2 = l_CommRing_toNonUnitalCommRing___redArg(x_1);
return x_2;
}
}
static lean_object* _init_l_Tower_Extend_horizontal___closed__2() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = l_Tower_Extend_horizontal___closed__1;
x_2 = l_NonUnitalNonAssocCommRing_toNonUnitalNonAssocCommSemiring___redArg(x_1);
return x_2;
}
}
static lean_object* _init_l_Tower_Extend_horizontal___closed__3() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = l_Tower_Extend_horizontal___closed__2;
x_2 = l_NonUnitalNonAssocSemiring_toMulZeroClass___redArg(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_Tower_Extend_horizontal(lean_object* x_1) {
_start:
{
lean_object* x_2; lean_object* x_3; lean_object* x_4; 
x_2 = l_Tower_Extend_horizontal___closed__3;
x_3 = lean_ctor_get(x_2, 1);
lean_inc(x_3);
x_4 = lean_alloc_closure((void*)(l_Tower_Extend_horizontal___lam__0), 2, 1);
lean_closure_set(x_4, 0, x_3);
return x_4;
}
}
LEAN_EXPORT lean_object* l_Tower_Extend_innerL___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; 
lean_inc(x_3);
x_4 = lean_apply_1(x_2, x_3);
x_5 = l_MulAut_conj___redArg(x_1);
x_6 = lean_apply_1(x_5, x_3);
x_7 = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(x_7, 0, x_4);
lean_ctor_set(x_7, 1, x_6);
return x_7;
}
}
LEAN_EXPORT lean_object* l_Tower_Extend_innerL(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6, lean_object* x_7, lean_object* x_8, lean_object* x_9) {
_start:
{
lean_object* x_10; 
x_10 = l_Tower_Extend_innerL___redArg(x_4, x_7, x_9);
return x_10;
}
}
LEAN_EXPORT lean_object* l_Tower_Extend_innerL___redArg___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; 
x_4 = l_Tower_Extend_innerL___redArg(x_1, x_2, x_3);
lean_dec_ref(x_1);
return x_4;
}
}
LEAN_EXPORT lean_object* l_Tower_Extend_innerL___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6, lean_object* x_7, lean_object* x_8, lean_object* x_9) {
_start:
{
lean_object* x_10; 
x_10 = l_Tower_Extend_innerL(x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9);
lean_dec(x_8);
lean_dec_ref(x_6);
lean_dec(x_5);
lean_dec_ref(x_4);
lean_dec(x_1);
return x_10;
}
}
lean_object* initialize_Init(uint8_t builtin, lean_object*);
lean_object* initialize_Tower_Extend(uint8_t builtin, lean_object*);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Tower_Conjugation(uint8_t builtin, lean_object* w) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Tower_Extend(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Tower_Extend_horizontal___lam__0___closed__0 = _init_l_Tower_Extend_horizontal___lam__0___closed__0();
lean_mark_persistent(l_Tower_Extend_horizontal___lam__0___closed__0);
l_Tower_Extend_horizontal___lam__0___closed__1 = _init_l_Tower_Extend_horizontal___lam__0___closed__1();
lean_mark_persistent(l_Tower_Extend_horizontal___lam__0___closed__1);
l_Tower_Extend_horizontal___closed__0 = _init_l_Tower_Extend_horizontal___closed__0();
lean_mark_persistent(l_Tower_Extend_horizontal___closed__0);
l_Tower_Extend_horizontal___closed__1 = _init_l_Tower_Extend_horizontal___closed__1();
lean_mark_persistent(l_Tower_Extend_horizontal___closed__1);
l_Tower_Extend_horizontal___closed__2 = _init_l_Tower_Extend_horizontal___closed__2();
lean_mark_persistent(l_Tower_Extend_horizontal___closed__2);
l_Tower_Extend_horizontal___closed__3 = _init_l_Tower_Extend_horizontal___closed__3();
lean_mark_persistent(l_Tower_Extend_horizontal___closed__3);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
