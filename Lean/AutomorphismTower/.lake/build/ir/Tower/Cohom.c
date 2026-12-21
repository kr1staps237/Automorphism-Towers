// Lean compiler output
// Module: Tower.Cohom
// Imports: Init Mathlib.GroupTheory.Subgroup.Center Mathlib.Algebra.Group.Action.End Mathlib.LinearAlgebra.Matrix.Transvection Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs Mathlib.Algebra.Field.ZMod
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
LEAN_EXPORT lean_object* l_Tower_Cohom_permMat(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Cohom_linear___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Cohom_permMat___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_NonUnitalNonAssocSemiring_toDistrib___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Cohom_twist(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Cohom_twist___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ZMod_commRing(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Cohom_line___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Cohom_tr___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Cohom_permGL___redArg___lam__0(lean_object*, lean_object*);
static lean_object* l_Tower_Cohom_act___redArg___closed__2;
LEAN_EXPORT lean_object* l_Tower_Cohom_act___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Cohom_permGL___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Cohom_act___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Field_toDivisionRing___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Cohom_act(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_CommRing_toNonUnitalCommRing___redArg(lean_object*);
lean_object* l_NonUnitalNonAssocCommRing_toNonUnitalNonAssocCommSemiring___redArg(lean_object*);
lean_object* l_Ring_toAddGroupWithOne___redArg(lean_object*);
lean_object* l_Matrix_GeneralLinearGroup_mkOfDetNeZero___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Cohom_shear(lean_object*, lean_object*, lean_object*);
static lean_object* l_Tower_Cohom_shear___redArg___closed__0;
lean_object* l_Matrix_transvection(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Cohom_linear(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Cohom_shear___redArg(lean_object*, lean_object*);
lean_object* l_NonUnitalNonAssocSemiring_toMulZeroClass___redArg(lean_object*);
static lean_object* l_Tower_Cohom_act___redArg___closed__1;
lean_object* l_Matrix_mulVec___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Equiv_symm___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Cohom_permGL(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Cohom_permMat___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* l_Tower_Cohom_act___redArg___closed__0;
lean_object* l_Matrix_transpose(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* l_Tower_Cohom_permMat___redArg___closed__0;
LEAN_EXPORT lean_object* l_Tower_Cohom_tr(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Cohom_line(lean_object*, lean_object*);
static lean_object* l_Tower_Cohom_permMat___redArg___lam__0___closed__0;
static lean_object* l_Tower_Cohom_tr___redArg___closed__1;
LEAN_EXPORT lean_object* l_Tower_Cohom_line___redArg___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Cohom_permGL___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Cohom_line___redArg(lean_object*);
static lean_object* l_Tower_Cohom_tr___redArg___closed__0;
lean_object* l_Equiv_refl(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Cohom_twist___redArg(lean_object*);
lean_object* l_ZMod_instField___redArg(lean_object*);
static lean_object* _init_l_Tower_Cohom_act___redArg___closed__0() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = lean_unsigned_to_nat(2u);
x_2 = l_ZMod_commRing(x_1);
return x_2;
}
}
static lean_object* _init_l_Tower_Cohom_act___redArg___closed__1() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = l_Tower_Cohom_act___redArg___closed__0;
x_2 = l_CommRing_toNonUnitalCommRing___redArg(x_1);
return x_2;
}
}
static lean_object* _init_l_Tower_Cohom_act___redArg___closed__2() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = l_Tower_Cohom_act___redArg___closed__1;
x_2 = l_NonUnitalNonAssocCommRing_toNonUnitalNonAssocCommSemiring___redArg(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_Tower_Cohom_act___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; lean_object* x_6; lean_object* x_7; 
x_5 = l_Tower_Cohom_act___redArg___closed__2;
x_6 = lean_ctor_get(x_2, 0);
lean_inc(x_6);
lean_dec_ref(x_2);
x_7 = l_Matrix_mulVec___redArg(x_5, x_1, x_6, x_3, x_4);
return x_7;
}
}
LEAN_EXPORT lean_object* l_Tower_Cohom_act(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6) {
_start:
{
lean_object* x_7; 
x_7 = l_Tower_Cohom_act___redArg(x_3, x_4, x_5, x_6);
return x_7;
}
}
LEAN_EXPORT lean_object* l_Tower_Cohom_act___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6) {
_start:
{
lean_object* x_7; 
x_7 = l_Tower_Cohom_act(x_1, x_2, x_3, x_4, x_5, x_6);
lean_dec_ref(x_2);
return x_7;
}
}
static lean_object* _init_l_Tower_Cohom_tr___redArg___closed__0() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = lean_unsigned_to_nat(2u);
x_2 = l_ZMod_instField___redArg(x_1);
return x_2;
}
}
static lean_object* _init_l_Tower_Cohom_tr___redArg___closed__1() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = l_Tower_Cohom_tr___redArg___closed__0;
x_2 = l_Field_toDivisionRing___redArg(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_Tower_Cohom_tr___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; lean_object* x_13; 
x_5 = l_Tower_Cohom_tr___redArg___closed__0;
x_6 = l_Tower_Cohom_act___redArg___closed__0;
x_7 = l_Tower_Cohom_tr___redArg___closed__1;
x_8 = lean_ctor_get(x_7, 0);
lean_inc_ref(x_8);
x_9 = l_Ring_toAddGroupWithOne___redArg(x_8);
x_10 = lean_ctor_get(x_9, 1);
lean_inc_ref(x_10);
lean_dec_ref(x_9);
x_11 = lean_ctor_get(x_10, 2);
lean_inc(x_11);
lean_dec_ref(x_10);
lean_inc_ref(x_1);
x_12 = lean_alloc_closure((void*)(l_Matrix_transvection), 9, 7);
lean_closure_set(x_12, 0, lean_box(0));
lean_closure_set(x_12, 1, lean_box(0));
lean_closure_set(x_12, 2, x_1);
lean_closure_set(x_12, 3, x_6);
lean_closure_set(x_12, 4, x_3);
lean_closure_set(x_12, 5, x_4);
lean_closure_set(x_12, 6, x_11);
x_13 = l_Matrix_GeneralLinearGroup_mkOfDetNeZero___redArg(x_1, x_2, x_5, x_12);
return x_13;
}
}
LEAN_EXPORT lean_object* l_Tower_Cohom_tr(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6) {
_start:
{
lean_object* x_7; 
x_7 = l_Tower_Cohom_tr___redArg(x_2, x_3, x_4, x_5);
return x_7;
}
}
LEAN_EXPORT lean_object* l_Tower_Cohom_twist___redArg(lean_object* x_1) {
_start:
{
uint8_t x_2; 
x_2 = !lean_is_exclusive(x_1);
if (x_2 == 0)
{
lean_object* x_3; lean_object* x_4; lean_object* x_5; lean_object* x_6; 
x_3 = lean_ctor_get(x_1, 0);
x_4 = lean_ctor_get(x_1, 1);
x_5 = lean_alloc_closure((void*)(l_Matrix_transpose), 6, 4);
lean_closure_set(x_5, 0, lean_box(0));
lean_closure_set(x_5, 1, lean_box(0));
lean_closure_set(x_5, 2, lean_box(0));
lean_closure_set(x_5, 3, x_4);
x_6 = lean_alloc_closure((void*)(l_Matrix_transpose), 6, 4);
lean_closure_set(x_6, 0, lean_box(0));
lean_closure_set(x_6, 1, lean_box(0));
lean_closure_set(x_6, 2, lean_box(0));
lean_closure_set(x_6, 3, x_3);
lean_ctor_set(x_1, 1, x_6);
lean_ctor_set(x_1, 0, x_5);
return x_1;
}
else
{
lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; 
x_7 = lean_ctor_get(x_1, 0);
x_8 = lean_ctor_get(x_1, 1);
lean_inc(x_8);
lean_inc(x_7);
lean_dec(x_1);
x_9 = lean_alloc_closure((void*)(l_Matrix_transpose), 6, 4);
lean_closure_set(x_9, 0, lean_box(0));
lean_closure_set(x_9, 1, lean_box(0));
lean_closure_set(x_9, 2, lean_box(0));
lean_closure_set(x_9, 3, x_8);
x_10 = lean_alloc_closure((void*)(l_Matrix_transpose), 6, 4);
lean_closure_set(x_10, 0, lean_box(0));
lean_closure_set(x_10, 1, lean_box(0));
lean_closure_set(x_10, 2, lean_box(0));
lean_closure_set(x_10, 3, x_7);
x_11 = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(x_11, 0, x_9);
lean_ctor_set(x_11, 1, x_10);
return x_11;
}
}
}
LEAN_EXPORT lean_object* l_Tower_Cohom_twist(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = l_Tower_Cohom_twist___redArg(x_4);
return x_5;
}
}
LEAN_EXPORT lean_object* l_Tower_Cohom_twist___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = l_Tower_Cohom_twist(x_1, x_2, x_3, x_4);
lean_dec(x_3);
lean_dec_ref(x_2);
return x_5;
}
}
static lean_object* _init_l_Tower_Cohom_permMat___redArg___lam__0___closed__0() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = l_Tower_Cohom_act___redArg___closed__2;
x_2 = l_NonUnitalNonAssocSemiring_toMulZeroClass___redArg(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_Tower_Cohom_permMat___redArg___lam__0(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; lean_object* x_6; lean_object* x_7; uint8_t x_8; 
x_5 = lean_ctor_get(x_1, 0);
lean_inc(x_5);
lean_dec_ref(x_1);
x_6 = lean_apply_1(x_5, x_4);
x_7 = lean_apply_2(x_2, x_3, x_6);
x_8 = lean_unbox(x_7);
if (x_8 == 0)
{
lean_object* x_9; lean_object* x_10; 
x_9 = l_Tower_Cohom_permMat___redArg___lam__0___closed__0;
x_10 = lean_ctor_get(x_9, 1);
lean_inc(x_10);
return x_10;
}
else
{
lean_object* x_11; lean_object* x_12; lean_object* x_13; lean_object* x_14; lean_object* x_15; 
x_11 = l_Tower_Cohom_tr___redArg___closed__1;
x_12 = lean_ctor_get(x_11, 0);
lean_inc_ref(x_12);
x_13 = l_Ring_toAddGroupWithOne___redArg(x_12);
x_14 = lean_ctor_get(x_13, 1);
lean_inc_ref(x_14);
lean_dec_ref(x_13);
x_15 = lean_ctor_get(x_14, 2);
lean_inc(x_15);
lean_dec_ref(x_14);
return x_15;
}
}
}
static lean_object* _init_l_Tower_Cohom_permMat___redArg___closed__0() {
_start:
{
lean_object* x_1; 
x_1 = l_Equiv_refl(lean_box(0));
return x_1;
}
}
LEAN_EXPORT lean_object* l_Tower_Cohom_permMat___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; 
x_5 = l_Tower_Cohom_permMat___redArg___closed__0;
x_6 = lean_ctor_get(x_5, 0);
lean_inc(x_6);
x_7 = lean_alloc_closure((void*)(l_Tower_Cohom_permMat___redArg___lam__0), 4, 2);
lean_closure_set(x_7, 0, x_2);
lean_closure_set(x_7, 1, x_1);
x_8 = lean_apply_3(x_6, x_7, x_3, x_4);
return x_8;
}
}
LEAN_EXPORT lean_object* l_Tower_Cohom_permMat(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5) {
_start:
{
lean_object* x_6; 
x_6 = l_Tower_Cohom_permMat___redArg(x_2, x_3, x_4, x_5);
return x_6;
}
}
LEAN_EXPORT lean_object* l_Tower_Cohom_permGL___redArg___lam__0(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; lean_object* x_4; lean_object* x_5; lean_object* x_6; 
lean_inc_ref(x_2);
lean_inc_ref(x_1);
x_3 = lean_alloc_closure((void*)(l_Tower_Cohom_permMat), 5, 3);
lean_closure_set(x_3, 0, lean_box(0));
lean_closure_set(x_3, 1, x_1);
lean_closure_set(x_3, 2, x_2);
x_4 = l_Equiv_symm___redArg(x_2);
x_5 = lean_alloc_closure((void*)(l_Tower_Cohom_permMat), 5, 3);
lean_closure_set(x_5, 0, lean_box(0));
lean_closure_set(x_5, 1, x_1);
lean_closure_set(x_5, 2, x_4);
x_6 = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(x_6, 0, x_3);
lean_ctor_set(x_6, 1, x_5);
return x_6;
}
}
LEAN_EXPORT lean_object* l_Tower_Cohom_permGL___redArg(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = lean_alloc_closure((void*)(l_Tower_Cohom_permGL___redArg___lam__0), 2, 1);
lean_closure_set(x_2, 0, x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_Tower_Cohom_permGL(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; 
x_4 = l_Tower_Cohom_permGL___redArg(x_2);
return x_4;
}
}
LEAN_EXPORT lean_object* l_Tower_Cohom_permGL___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; 
x_4 = l_Tower_Cohom_permGL(x_1, x_2, x_3);
lean_dec(x_3);
return x_4;
}
}
LEAN_EXPORT lean_object* l_Tower_Cohom_line___redArg___lam__0(lean_object* x_1) {
_start:
{
lean_object* x_2; lean_object* x_3; 
x_2 = l_Tower_Cohom_permMat___redArg___lam__0___closed__0;
x_3 = lean_ctor_get(x_2, 1);
lean_inc(x_3);
return x_3;
}
}
LEAN_EXPORT lean_object* l_Tower_Cohom_line___redArg(lean_object* x_1) {
_start:
{
lean_object* x_2; lean_object* x_3; 
x_2 = lean_alloc_closure((void*)(l_Tower_Cohom_line___redArg___lam__0___boxed), 1, 0);
x_3 = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(x_3, 0, x_2);
lean_ctor_set(x_3, 1, x_1);
return x_3;
}
}
LEAN_EXPORT lean_object* l_Tower_Cohom_line(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = l_Tower_Cohom_line___redArg(x_2);
return x_3;
}
}
LEAN_EXPORT lean_object* l_Tower_Cohom_line___redArg___lam__0___boxed(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = l_Tower_Cohom_line___redArg___lam__0(x_1);
lean_dec(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_Tower_Cohom_linear___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
uint8_t x_5; 
x_5 = !lean_is_exclusive(x_4);
if (x_5 == 0)
{
lean_object* x_6; lean_object* x_7; 
x_6 = lean_ctor_get(x_4, 0);
x_7 = lean_alloc_closure((void*)(l_Tower_Cohom_act___boxed), 6, 5);
lean_closure_set(x_7, 0, lean_box(0));
lean_closure_set(x_7, 1, x_1);
lean_closure_set(x_7, 2, x_2);
lean_closure_set(x_7, 3, x_3);
lean_closure_set(x_7, 4, x_6);
lean_ctor_set(x_4, 0, x_7);
return x_4;
}
else
{
lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; 
x_8 = lean_ctor_get(x_4, 0);
x_9 = lean_ctor_get(x_4, 1);
lean_inc(x_9);
lean_inc(x_8);
lean_dec(x_4);
x_10 = lean_alloc_closure((void*)(l_Tower_Cohom_act___boxed), 6, 5);
lean_closure_set(x_10, 0, lean_box(0));
lean_closure_set(x_10, 1, x_1);
lean_closure_set(x_10, 2, x_2);
lean_closure_set(x_10, 3, x_3);
lean_closure_set(x_10, 4, x_8);
x_11 = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(x_11, 0, x_10);
lean_ctor_set(x_11, 1, x_9);
return x_11;
}
}
}
LEAN_EXPORT lean_object* l_Tower_Cohom_linear(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5) {
_start:
{
lean_object* x_6; 
x_6 = l_Tower_Cohom_linear___redArg(x_2, x_3, x_4, x_5);
return x_6;
}
}
static lean_object* _init_l_Tower_Cohom_shear___redArg___closed__0() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = l_Tower_Cohom_act___redArg___closed__2;
x_2 = l_NonUnitalNonAssocSemiring_toDistrib___redArg(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_Tower_Cohom_shear___redArg(lean_object* x_1, lean_object* x_2) {
_start:
{
uint8_t x_3; 
x_3 = !lean_is_exclusive(x_2);
if (x_3 == 0)
{
lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; 
x_4 = lean_ctor_get(x_2, 0);
x_5 = lean_ctor_get(x_2, 1);
x_6 = l_Tower_Cohom_shear___redArg___closed__0;
x_7 = lean_ctor_get(x_6, 1);
lean_inc(x_7);
lean_inc(x_4);
x_8 = lean_apply_1(x_4, x_1);
x_9 = lean_apply_2(x_7, x_5, x_8);
lean_ctor_set(x_2, 1, x_9);
return x_2;
}
else
{
lean_object* x_10; lean_object* x_11; lean_object* x_12; lean_object* x_13; lean_object* x_14; lean_object* x_15; lean_object* x_16; 
x_10 = lean_ctor_get(x_2, 0);
x_11 = lean_ctor_get(x_2, 1);
lean_inc(x_11);
lean_inc(x_10);
lean_dec(x_2);
x_12 = l_Tower_Cohom_shear___redArg___closed__0;
x_13 = lean_ctor_get(x_12, 1);
lean_inc(x_13);
lean_inc(x_10);
x_14 = lean_apply_1(x_10, x_1);
x_15 = lean_apply_2(x_13, x_11, x_14);
x_16 = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(x_16, 0, x_10);
lean_ctor_set(x_16, 1, x_15);
return x_16;
}
}
}
LEAN_EXPORT lean_object* l_Tower_Cohom_shear(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; 
x_4 = l_Tower_Cohom_shear___redArg(x_2, x_3);
return x_4;
}
}
lean_object* initialize_Init(uint8_t builtin, lean_object*);
lean_object* initialize_Mathlib_GroupTheory_Subgroup_Center(uint8_t builtin, lean_object*);
lean_object* initialize_Mathlib_Algebra_Group_Action_End(uint8_t builtin, lean_object*);
lean_object* initialize_Mathlib_LinearAlgebra_Matrix_Transvection(uint8_t builtin, lean_object*);
lean_object* initialize_Mathlib_LinearAlgebra_Matrix_GeneralLinearGroup_Defs(uint8_t builtin, lean_object*);
lean_object* initialize_Mathlib_Algebra_Field_ZMod(uint8_t builtin, lean_object*);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Tower_Cohom(uint8_t builtin, lean_object* w) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Mathlib_GroupTheory_Subgroup_Center(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Mathlib_Algebra_Group_Action_End(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Mathlib_LinearAlgebra_Matrix_Transvection(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Mathlib_LinearAlgebra_Matrix_GeneralLinearGroup_Defs(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Mathlib_Algebra_Field_ZMod(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Tower_Cohom_act___redArg___closed__0 = _init_l_Tower_Cohom_act___redArg___closed__0();
lean_mark_persistent(l_Tower_Cohom_act___redArg___closed__0);
l_Tower_Cohom_act___redArg___closed__1 = _init_l_Tower_Cohom_act___redArg___closed__1();
lean_mark_persistent(l_Tower_Cohom_act___redArg___closed__1);
l_Tower_Cohom_act___redArg___closed__2 = _init_l_Tower_Cohom_act___redArg___closed__2();
lean_mark_persistent(l_Tower_Cohom_act___redArg___closed__2);
l_Tower_Cohom_tr___redArg___closed__0 = _init_l_Tower_Cohom_tr___redArg___closed__0();
lean_mark_persistent(l_Tower_Cohom_tr___redArg___closed__0);
l_Tower_Cohom_tr___redArg___closed__1 = _init_l_Tower_Cohom_tr___redArg___closed__1();
lean_mark_persistent(l_Tower_Cohom_tr___redArg___closed__1);
l_Tower_Cohom_permMat___redArg___lam__0___closed__0 = _init_l_Tower_Cohom_permMat___redArg___lam__0___closed__0();
lean_mark_persistent(l_Tower_Cohom_permMat___redArg___lam__0___closed__0);
l_Tower_Cohom_permMat___redArg___closed__0 = _init_l_Tower_Cohom_permMat___redArg___closed__0();
lean_mark_persistent(l_Tower_Cohom_permMat___redArg___closed__0);
l_Tower_Cohom_shear___redArg___closed__0 = _init_l_Tower_Cohom_shear___redArg___closed__0();
lean_mark_persistent(l_Tower_Cohom_shear___redArg___closed__0);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
