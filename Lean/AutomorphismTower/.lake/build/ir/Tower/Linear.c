// Lean compiler output
// Module: Tower.Linear
// Imports: Init Tower.Cohom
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
LEAN_EXPORT lean_object* l_Tower_Linear_mask___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Linear_onRow(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Linear_mask___redArg___boxed(lean_object*, lean_object*, lean_object*);
static lean_object* l_Tower_Linear_mask___redArg___closed__3;
lean_object* l_ZMod_commRing(lean_object*);
lean_object* l_Pi_mulSingle___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Linear_coeff(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Linear_dot___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t l_ZMod_decidableEq(lean_object*, lean_object*, lean_object*);
static lean_object* l_Tower_Linear_mask___redArg___closed__1;
lean_object* l_Finset_prod___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Tower_Cohom_act___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Linear_coeff___redArg___lam__0___boxed(lean_object*, lean_object*);
lean_object* l_CommRing_toNonUnitalCommRing___redArg(lean_object*);
lean_object* l_NonUnitalNonAssocCommRing_toNonUnitalNonAssocCommSemiring___redArg(lean_object*);
lean_object* l_DivInvOneMonoid_toInvOneClass___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Linear_coeff___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_NonUnitalNonAssocSemiring_toMulZeroClass___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Linear_dot(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Linear_applyMat___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Linear_tensor___redArg___lam__0(lean_object*, lean_object*, lean_object*);
static lean_object* l_Tower_Linear_binaryCoords___lam__2___closed__0;
LEAN_EXPORT lean_object* l_Tower_Linear_tensor___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* l_Tower_Linear_binaryCoords___lam__0___closed__0;
LEAN_EXPORT lean_object* l_Tower_Linear_onRow___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Linear_binaryCoords___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Linear_binaryCoords___lam__1(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Linear_binaryCoords___lam__2(lean_object*, lean_object*);
static lean_object* l_Tower_Linear_mask___redArg___closed__2;
LEAN_EXPORT lean_object* l_Tower_Linear_tensor(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Multiplicative_toAdd(lean_object*);
lean_object* l_Multiplicative_ofAdd(lean_object*);
static lean_object* l_Tower_Linear_binaryCoords___lam__0___closed__1;
static lean_object* l_Tower_Linear_mask___redArg___closed__0;
LEAN_EXPORT lean_object* l_Tower_Linear_coeff___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Linear_binaryCoords(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Linear_dot___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Linear_mask___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Linear_coeff___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Linear_applyMat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Linear_dot___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Tower_Cohom_twist___redArg(lean_object*);
static lean_object* l_Tower_Linear_binaryCoords___lam__1___closed__0;
LEAN_EXPORT lean_object* l_Tower_Linear_tensor___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Linear_coeff___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Linear_coeff___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Linear_mask(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_Tower_Linear_mask___redArg___closed__0() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = lean_unsigned_to_nat(2u);
x_2 = l_ZMod_commRing(x_1);
return x_2;
}
}
static lean_object* _init_l_Tower_Linear_mask___redArg___closed__1() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = l_Tower_Linear_mask___redArg___closed__0;
x_2 = l_CommRing_toNonUnitalCommRing___redArg(x_1);
return x_2;
}
}
static lean_object* _init_l_Tower_Linear_mask___redArg___closed__2() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = l_Tower_Linear_mask___redArg___closed__1;
x_2 = l_NonUnitalNonAssocCommRing_toNonUnitalNonAssocCommSemiring___redArg(x_1);
return x_2;
}
}
static lean_object* _init_l_Tower_Linear_mask___redArg___closed__3() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = l_Tower_Linear_mask___redArg___closed__2;
x_2 = l_NonUnitalNonAssocSemiring_toMulZeroClass___redArg(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_Tower_Linear_mask___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; lean_object* x_5; lean_object* x_6; uint8_t x_7; 
x_4 = lean_unsigned_to_nat(2u);
x_5 = l_Tower_Linear_mask___redArg___closed__3;
x_6 = lean_ctor_get(x_5, 1);
lean_inc(x_6);
x_7 = l_ZMod_decidableEq(x_4, x_2, x_6);
lean_dec(x_6);
if (x_7 == 0)
{
lean_inc(x_3);
return x_3;
}
else
{
lean_object* x_8; lean_object* x_9; 
x_8 = l_DivInvOneMonoid_toInvOneClass___redArg(x_1);
x_9 = lean_ctor_get(x_8, 0);
lean_inc(x_9);
lean_dec_ref(x_8);
return x_9;
}
}
}
LEAN_EXPORT lean_object* l_Tower_Linear_mask(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = l_Tower_Linear_mask___redArg(x_2, x_3, x_4);
return x_5;
}
}
LEAN_EXPORT lean_object* l_Tower_Linear_mask___redArg___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; 
x_4 = l_Tower_Linear_mask___redArg(x_1, x_2, x_3);
lean_dec(x_3);
lean_dec(x_2);
lean_dec_ref(x_1);
return x_4;
}
}
LEAN_EXPORT lean_object* l_Tower_Linear_mask___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = l_Tower_Linear_mask(x_1, x_2, x_3, x_4);
lean_dec(x_4);
lean_dec(x_3);
lean_dec_ref(x_2);
return x_5;
}
}
LEAN_EXPORT lean_object* l_Tower_Linear_dot___redArg___lam__0(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; lean_object* x_6; lean_object* x_7; 
lean_inc(x_4);
x_5 = lean_apply_1(x_1, x_4);
x_6 = lean_apply_1(x_2, x_4);
x_7 = l_Tower_Linear_mask___redArg(x_3, x_5, x_6);
lean_dec(x_6);
lean_dec(x_5);
return x_7;
}
}
LEAN_EXPORT lean_object* l_Tower_Linear_dot___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; lean_object* x_6; lean_object* x_7; 
x_5 = lean_ctor_get(x_2, 0);
lean_inc_ref(x_5);
x_6 = lean_alloc_closure((void*)(l_Tower_Linear_dot___redArg___lam__0___boxed), 4, 3);
lean_closure_set(x_6, 0, x_3);
lean_closure_set(x_6, 1, x_4);
lean_closure_set(x_6, 2, x_2);
x_7 = l_Finset_prod___redArg(x_5, x_1, x_6);
lean_dec_ref(x_5);
return x_7;
}
}
LEAN_EXPORT lean_object* l_Tower_Linear_dot(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6) {
_start:
{
lean_object* x_7; 
x_7 = l_Tower_Linear_dot___redArg(x_3, x_4, x_5, x_6);
return x_7;
}
}
LEAN_EXPORT lean_object* l_Tower_Linear_dot___redArg___lam__0___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = l_Tower_Linear_dot___redArg___lam__0(x_1, x_2, x_3, x_4);
lean_dec_ref(x_3);
return x_5;
}
}
LEAN_EXPORT lean_object* l_Tower_Linear_applyMat___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5) {
_start:
{
lean_object* x_6; lean_object* x_7; 
x_6 = lean_apply_1(x_3, x_5);
x_7 = l_Tower_Linear_dot___redArg(x_1, x_2, x_6, x_4);
return x_7;
}
}
LEAN_EXPORT lean_object* l_Tower_Linear_applyMat(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6, lean_object* x_7) {
_start:
{
lean_object* x_8; 
x_8 = l_Tower_Linear_applyMat___redArg(x_3, x_4, x_5, x_6, x_7);
return x_8;
}
}
LEAN_EXPORT lean_object* l_Tower_Linear_tensor___redArg___lam__0(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
uint8_t x_4; 
x_4 = !lean_is_exclusive(x_3);
if (x_4 == 0)
{
lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; 
x_5 = lean_ctor_get(x_3, 0);
x_6 = lean_ctor_get(x_3, 1);
lean_inc_ref(x_2);
lean_inc(x_1);
x_7 = lean_alloc_closure((void*)(l_Tower_Linear_applyMat), 7, 5);
lean_closure_set(x_7, 0, lean_box(0));
lean_closure_set(x_7, 1, lean_box(0));
lean_closure_set(x_7, 2, x_1);
lean_closure_set(x_7, 3, x_2);
lean_closure_set(x_7, 4, x_5);
x_8 = lean_alloc_closure((void*)(l_Tower_Linear_applyMat), 7, 5);
lean_closure_set(x_8, 0, lean_box(0));
lean_closure_set(x_8, 1, lean_box(0));
lean_closure_set(x_8, 2, x_1);
lean_closure_set(x_8, 3, x_2);
lean_closure_set(x_8, 4, x_6);
lean_ctor_set(x_3, 1, x_8);
lean_ctor_set(x_3, 0, x_7);
return x_3;
}
else
{
lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; lean_object* x_13; 
x_9 = lean_ctor_get(x_3, 0);
x_10 = lean_ctor_get(x_3, 1);
lean_inc(x_10);
lean_inc(x_9);
lean_dec(x_3);
lean_inc_ref(x_2);
lean_inc(x_1);
x_11 = lean_alloc_closure((void*)(l_Tower_Linear_applyMat), 7, 5);
lean_closure_set(x_11, 0, lean_box(0));
lean_closure_set(x_11, 1, lean_box(0));
lean_closure_set(x_11, 2, x_1);
lean_closure_set(x_11, 3, x_2);
lean_closure_set(x_11, 4, x_9);
x_12 = lean_alloc_closure((void*)(l_Tower_Linear_applyMat), 7, 5);
lean_closure_set(x_12, 0, lean_box(0));
lean_closure_set(x_12, 1, lean_box(0));
lean_closure_set(x_12, 2, x_1);
lean_closure_set(x_12, 3, x_2);
lean_closure_set(x_12, 4, x_10);
x_13 = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(x_13, 0, x_11);
lean_ctor_set(x_13, 1, x_12);
return x_13;
}
}
}
LEAN_EXPORT lean_object* l_Tower_Linear_tensor___redArg(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = lean_alloc_closure((void*)(l_Tower_Linear_tensor___redArg___lam__0), 3, 2);
lean_closure_set(x_3, 0, x_1);
lean_closure_set(x_3, 1, x_2);
return x_3;
}
}
LEAN_EXPORT lean_object* l_Tower_Linear_tensor(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6) {
_start:
{
lean_object* x_7; 
x_7 = l_Tower_Linear_tensor___redArg(x_3, x_4);
return x_7;
}
}
LEAN_EXPORT lean_object* l_Tower_Linear_tensor___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6) {
_start:
{
lean_object* x_7; 
x_7 = l_Tower_Linear_tensor(x_1, x_2, x_3, x_4, x_5, x_6);
lean_dec_ref(x_6);
return x_7;
}
}
LEAN_EXPORT lean_object* l_Tower_Linear_coeff___redArg___lam__0(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_inc(x_1);
return x_1;
}
}
LEAN_EXPORT lean_object* l_Tower_Linear_coeff___redArg___lam__1(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5) {
_start:
{
lean_object* x_6; lean_object* x_7; 
lean_inc(x_3);
x_6 = lean_alloc_closure((void*)(l_Pi_mulSingle___boxed), 7, 6);
lean_closure_set(x_6, 0, lean_box(0));
lean_closure_set(x_6, 1, lean_box(0));
lean_closure_set(x_6, 2, x_1);
lean_closure_set(x_6, 3, x_2);
lean_closure_set(x_6, 4, x_3);
lean_closure_set(x_6, 5, x_5);
x_7 = lean_apply_2(x_4, x_6, x_3);
return x_7;
}
}
LEAN_EXPORT lean_object* l_Tower_Linear_coeff___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; 
x_5 = l_DivInvOneMonoid_toInvOneClass___redArg(x_1);
x_6 = lean_ctor_get(x_5, 0);
lean_inc(x_6);
lean_dec_ref(x_5);
x_7 = lean_alloc_closure((void*)(l_Tower_Linear_coeff___redArg___lam__0___boxed), 2, 1);
lean_closure_set(x_7, 0, x_6);
x_8 = lean_alloc_closure((void*)(l_Tower_Linear_coeff___redArg___lam__1), 5, 4);
lean_closure_set(x_8, 0, x_7);
lean_closure_set(x_8, 1, x_2);
lean_closure_set(x_8, 2, x_4);
lean_closure_set(x_8, 3, x_3);
return x_8;
}
}
LEAN_EXPORT lean_object* l_Tower_Linear_coeff(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6, lean_object* x_7, lean_object* x_8) {
_start:
{
lean_object* x_9; 
x_9 = l_Tower_Linear_coeff___redArg(x_4, x_6, x_7, x_8);
return x_9;
}
}
LEAN_EXPORT lean_object* l_Tower_Linear_coeff___redArg___lam__0___boxed(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = l_Tower_Linear_coeff___redArg___lam__0(x_1, x_2);
lean_dec(x_2);
lean_dec(x_1);
return x_3;
}
}
LEAN_EXPORT lean_object* l_Tower_Linear_coeff___redArg___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = l_Tower_Linear_coeff___redArg(x_1, x_2, x_3, x_4);
lean_dec_ref(x_1);
return x_5;
}
}
LEAN_EXPORT lean_object* l_Tower_Linear_coeff___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6, lean_object* x_7, lean_object* x_8) {
_start:
{
lean_object* x_9; 
x_9 = l_Tower_Linear_coeff(x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8);
lean_dec_ref(x_5);
lean_dec_ref(x_4);
return x_9;
}
}
static lean_object* _init_l_Tower_Linear_binaryCoords___lam__0___closed__0() {
_start:
{
lean_object* x_1; 
x_1 = l_Multiplicative_toAdd(lean_box(0));
return x_1;
}
}
static lean_object* _init_l_Tower_Linear_binaryCoords___lam__0___closed__1() {
_start:
{
lean_object* x_1; 
x_1 = l_Multiplicative_ofAdd(lean_box(0));
return x_1;
}
}
LEAN_EXPORT lean_object* l_Tower_Linear_binaryCoords___lam__0(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; 
x_3 = l_Tower_Linear_binaryCoords___lam__0___closed__0;
x_4 = lean_ctor_get(x_3, 0);
lean_inc(x_4);
x_5 = l_Tower_Linear_binaryCoords___lam__0___closed__1;
x_6 = lean_ctor_get(x_5, 0);
lean_inc(x_6);
x_7 = lean_apply_2(x_4, x_1, x_2);
x_8 = lean_apply_1(x_6, x_7);
return x_8;
}
}
static lean_object* _init_l_Tower_Linear_binaryCoords___lam__1___closed__0() {
_start:
{
lean_object* x_1; 
x_1 = l_Multiplicative_toAdd(lean_box(0));
return x_1;
}
}
LEAN_EXPORT lean_object* l_Tower_Linear_binaryCoords___lam__1(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; lean_object* x_4; lean_object* x_5; lean_object* x_6; 
x_3 = l_Tower_Linear_binaryCoords___lam__1___closed__0;
x_4 = lean_ctor_get(x_3, 0);
lean_inc(x_4);
x_5 = lean_apply_1(x_1, x_2);
x_6 = lean_apply_1(x_4, x_5);
return x_6;
}
}
static lean_object* _init_l_Tower_Linear_binaryCoords___lam__2___closed__0() {
_start:
{
lean_object* x_1; 
x_1 = l_Multiplicative_ofAdd(lean_box(0));
return x_1;
}
}
LEAN_EXPORT lean_object* l_Tower_Linear_binaryCoords___lam__2(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; lean_object* x_4; lean_object* x_5; lean_object* x_6; 
x_3 = l_Tower_Linear_binaryCoords___lam__2___closed__0;
x_4 = lean_ctor_get(x_3, 0);
lean_inc(x_4);
x_5 = lean_alloc_closure((void*)(l_Tower_Linear_binaryCoords___lam__1), 2, 1);
lean_closure_set(x_5, 0, x_1);
x_6 = lean_apply_2(x_4, x_5, x_2);
return x_6;
}
}
LEAN_EXPORT lean_object* l_Tower_Linear_binaryCoords(lean_object* x_1) {
_start:
{
lean_object* x_2; lean_object* x_3; lean_object* x_4; 
x_2 = lean_alloc_closure((void*)(l_Tower_Linear_binaryCoords___lam__0), 2, 0);
x_3 = lean_alloc_closure((void*)(l_Tower_Linear_binaryCoords___lam__2), 2, 0);
x_4 = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(x_4, 0, x_2);
lean_ctor_set(x_4, 1, x_3);
return x_4;
}
}
LEAN_EXPORT lean_object* l_Tower_Linear_onRow___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5) {
_start:
{
lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; lean_object* x_13; 
x_6 = l_Tower_Linear_binaryCoords___lam__0___closed__0;
x_7 = lean_ctor_get(x_6, 0);
lean_inc(x_7);
x_8 = l_Tower_Linear_binaryCoords___lam__2___closed__0;
x_9 = lean_ctor_get(x_8, 0);
lean_inc(x_9);
x_10 = l_Tower_Cohom_twist___redArg(x_3);
x_11 = lean_apply_1(x_7, x_4);
x_12 = lean_alloc_closure((void*)(l_Tower_Cohom_act___boxed), 6, 5);
lean_closure_set(x_12, 0, lean_box(0));
lean_closure_set(x_12, 1, x_2);
lean_closure_set(x_12, 2, x_1);
lean_closure_set(x_12, 3, x_10);
lean_closure_set(x_12, 4, x_11);
x_13 = lean_apply_2(x_9, x_12, x_5);
return x_13;
}
}
LEAN_EXPORT lean_object* l_Tower_Linear_onRow(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6) {
_start:
{
lean_object* x_7; 
x_7 = l_Tower_Linear_onRow___redArg(x_2, x_3, x_4, x_5, x_6);
return x_7;
}
}
lean_object* initialize_Init(uint8_t builtin, lean_object*);
lean_object* initialize_Tower_Cohom(uint8_t builtin, lean_object*);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Tower_Linear(uint8_t builtin, lean_object* w) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Tower_Cohom(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Tower_Linear_mask___redArg___closed__0 = _init_l_Tower_Linear_mask___redArg___closed__0();
lean_mark_persistent(l_Tower_Linear_mask___redArg___closed__0);
l_Tower_Linear_mask___redArg___closed__1 = _init_l_Tower_Linear_mask___redArg___closed__1();
lean_mark_persistent(l_Tower_Linear_mask___redArg___closed__1);
l_Tower_Linear_mask___redArg___closed__2 = _init_l_Tower_Linear_mask___redArg___closed__2();
lean_mark_persistent(l_Tower_Linear_mask___redArg___closed__2);
l_Tower_Linear_mask___redArg___closed__3 = _init_l_Tower_Linear_mask___redArg___closed__3();
lean_mark_persistent(l_Tower_Linear_mask___redArg___closed__3);
l_Tower_Linear_binaryCoords___lam__0___closed__0 = _init_l_Tower_Linear_binaryCoords___lam__0___closed__0();
lean_mark_persistent(l_Tower_Linear_binaryCoords___lam__0___closed__0);
l_Tower_Linear_binaryCoords___lam__0___closed__1 = _init_l_Tower_Linear_binaryCoords___lam__0___closed__1();
lean_mark_persistent(l_Tower_Linear_binaryCoords___lam__0___closed__1);
l_Tower_Linear_binaryCoords___lam__1___closed__0 = _init_l_Tower_Linear_binaryCoords___lam__1___closed__0();
lean_mark_persistent(l_Tower_Linear_binaryCoords___lam__1___closed__0);
l_Tower_Linear_binaryCoords___lam__2___closed__0 = _init_l_Tower_Linear_binaryCoords___lam__2___closed__0();
lean_mark_persistent(l_Tower_Linear_binaryCoords___lam__2___closed__0);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
