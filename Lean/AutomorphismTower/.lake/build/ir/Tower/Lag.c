// Lean compiler output
// Module: Tower.Lag
// Imports: Init Tower.Divergence Tower.LagSplit Tower.Conjugation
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
LEAN_EXPORT lean_object* l_Tower_Lag_canonical___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Lag_C(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Lag_linear___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_SemidirectProduct_inr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Lag_linear___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Lag_linear___redArg___lam__1(lean_object*, lean_object*, lean_object*);
lean_object* l_Field_toDivisionRing___redArg(lean_object*);
lean_object* l_Prod_subNegMonoid___redArg(lean_object*, lean_object*);
lean_object* l_Pi_group___redArg(lean_object*);
lean_object* l_Multiplicative_divInvMonoid___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Lag_linear___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Lag_linear___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Lag_linear(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Monoid_toMulOneClass___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Lag_linear___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Lag_canonical(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_MonoidHom_comp___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Lag_C___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_MonoidHom_inr___redArg(lean_object*);
lean_object* l_Equiv_refl(lean_object*);
static lean_object* l_Tower_Lag_canonical___closed__0;
lean_object* l_Ring_toAddCommGroup___redArg(lean_object*);
lean_object* l_ZMod_instField___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Lag_linear___redArg___lam__0___boxed(lean_object*, lean_object*);
static lean_object* l_Tower_Lag_linear___redArg___closed__0;
lean_object* l_Pi_addCommGroup___redArg(lean_object*);
static lean_object* l_Tower_Lag_linear___redArg___closed__1;
static lean_object* _init_l_Tower_Lag_canonical___closed__0() {
_start:
{
lean_object* x_1; 
x_1 = l_Equiv_refl(lean_box(0));
return x_1;
}
}
LEAN_EXPORT lean_object* l_Tower_Lag_canonical(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = l_Tower_Lag_canonical___closed__0;
return x_5;
}
}
LEAN_EXPORT lean_object* l_Tower_Lag_canonical___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = l_Tower_Lag_canonical(x_1, x_2, x_3, x_4);
lean_dec(x_4);
lean_dec_ref(x_2);
return x_5;
}
}
LEAN_EXPORT lean_object* l_Tower_Lag_linear___redArg___lam__0(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_inc_ref(x_1);
return x_1;
}
}
LEAN_EXPORT lean_object* l_Tower_Lag_linear___redArg___lam__1(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; lean_object* x_5; lean_object* x_6; 
x_4 = l_Pi_addCommGroup___redArg(x_1);
x_5 = l_Prod_subNegMonoid___redArg(x_4, x_2);
x_6 = l_Multiplicative_divInvMonoid___redArg(x_5);
return x_6;
}
}
static lean_object* _init_l_Tower_Lag_linear___redArg___closed__0() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = lean_unsigned_to_nat(2u);
x_2 = l_ZMod_instField___redArg(x_1);
return x_2;
}
}
static lean_object* _init_l_Tower_Lag_linear___redArg___closed__1() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = l_Tower_Lag_linear___redArg___closed__0;
x_2 = l_Field_toDivisionRing___redArg(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_Tower_Lag_linear___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; lean_object* x_13; lean_object* x_14; lean_object* x_15; lean_object* x_16; lean_object* x_17; lean_object* x_18; 
x_4 = l_Tower_Lag_linear___redArg___closed__1;
x_5 = lean_ctor_get(x_4, 0);
lean_inc_ref(x_5);
x_6 = l_Ring_toAddCommGroup___redArg(x_5);
x_7 = lean_ctor_get(x_1, 0);
lean_inc_ref(x_6);
x_8 = lean_alloc_closure((void*)(l_Tower_Lag_linear___redArg___lam__0___boxed), 2, 1);
lean_closure_set(x_8, 0, x_6);
x_9 = lean_alloc_closure((void*)(l_Tower_Lag_linear___redArg___lam__1___boxed), 3, 2);
lean_closure_set(x_9, 0, x_8);
lean_closure_set(x_9, 1, x_6);
x_10 = l_Monoid_toMulOneClass___redArg(x_7);
x_11 = l_Pi_group___redArg(x_9);
x_12 = lean_ctor_get(x_2, 0);
lean_inc_ref(x_12);
lean_dec_ref(x_2);
x_13 = lean_apply_1(x_12, x_3);
x_14 = lean_ctor_get(x_13, 3);
lean_inc(x_14);
lean_dec_ref(x_13);
x_15 = l_MonoidHom_inr___redArg(x_10);
x_16 = l_SemidirectProduct_inr___redArg(x_11);
lean_dec_ref(x_11);
x_17 = l_MonoidHom_comp___redArg(x_16, x_14);
x_18 = l_MonoidHom_comp___redArg(x_15, x_17);
return x_18;
}
}
LEAN_EXPORT lean_object* l_Tower_Lag_linear(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6, lean_object* x_7, lean_object* x_8) {
_start:
{
lean_object* x_9; 
x_9 = l_Tower_Lag_linear___redArg(x_6, x_7, x_8);
return x_9;
}
}
LEAN_EXPORT lean_object* l_Tower_Lag_linear___redArg___lam__0___boxed(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = l_Tower_Lag_linear___redArg___lam__0(x_1, x_2);
lean_dec(x_2);
lean_dec_ref(x_1);
return x_3;
}
}
LEAN_EXPORT lean_object* l_Tower_Lag_linear___redArg___lam__1___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; 
x_4 = l_Tower_Lag_linear___redArg___lam__1(x_1, x_2, x_3);
lean_dec(x_3);
return x_4;
}
}
LEAN_EXPORT lean_object* l_Tower_Lag_linear___redArg___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; 
x_4 = l_Tower_Lag_linear___redArg(x_1, x_2, x_3);
lean_dec_ref(x_1);
return x_4;
}
}
LEAN_EXPORT lean_object* l_Tower_Lag_linear___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6, lean_object* x_7, lean_object* x_8) {
_start:
{
lean_object* x_9; 
x_9 = l_Tower_Lag_linear(x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8);
lean_dec_ref(x_6);
lean_dec_ref(x_5);
lean_dec_ref(x_2);
return x_9;
}
}
LEAN_EXPORT lean_object* l_Tower_Lag_C(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6, lean_object* x_7, lean_object* x_8, lean_object* x_9, lean_object* x_10, lean_object* x_11) {
_start:
{
lean_object* x_12; 
x_12 = lean_box(0);
return x_12;
}
}
LEAN_EXPORT lean_object* l_Tower_Lag_C___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6, lean_object* x_7, lean_object* x_8, lean_object* x_9, lean_object* x_10, lean_object* x_11) {
_start:
{
lean_object* x_12; 
x_12 = l_Tower_Lag_C(x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9, x_10, x_11);
lean_dec(x_11);
lean_dec_ref(x_8);
lean_dec_ref(x_7);
lean_dec_ref(x_6);
lean_dec_ref(x_5);
lean_dec_ref(x_4);
return x_12;
}
}
lean_object* initialize_Init(uint8_t builtin, lean_object*);
lean_object* initialize_Tower_Divergence(uint8_t builtin, lean_object*);
lean_object* initialize_Tower_LagSplit(uint8_t builtin, lean_object*);
lean_object* initialize_Tower_Conjugation(uint8_t builtin, lean_object*);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Tower_Lag(uint8_t builtin, lean_object* w) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Tower_Divergence(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Tower_LagSplit(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Tower_Conjugation(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Tower_Lag_canonical___closed__0 = _init_l_Tower_Lag_canonical___closed__0();
lean_mark_persistent(l_Tower_Lag_canonical___closed__0);
l_Tower_Lag_linear___redArg___closed__0 = _init_l_Tower_Lag_linear___redArg___closed__0();
lean_mark_persistent(l_Tower_Lag_linear___redArg___closed__0);
l_Tower_Lag_linear___redArg___closed__1 = _init_l_Tower_Lag_linear___redArg___closed__1();
lean_mark_persistent(l_Tower_Lag_linear___redArg___closed__1);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
