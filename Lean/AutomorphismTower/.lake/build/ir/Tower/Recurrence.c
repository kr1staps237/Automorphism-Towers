// Lean compiler output
// Module: Tower.Recurrence
// Imports: Init Tower.Split Tower.Variable Tower.Limit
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
LEAN_EXPORT lean_object* l_Tower_Iteration_extra(lean_object*);
LEAN_EXPORT lean_object* l___private_Tower_Recurrence_0__Tower_Iteration_extra_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Iteration_copies(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Iteration_Start_ctorIdx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Iteration_stageGroup___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Iteration_stageGroup(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Iteration_tower___redArg___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Iteration_rank___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Iteration_copies___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Tower_Recurrence_0__Tower_Iteration_extra_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_SemidirectProduct_instGroup___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Iteration_Block_ctorIdx(lean_object*, lean_object*);
lean_object* l_Tower_diagonal___redArg___lam__2(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Iteration_extra___boxed(lean_object*);
static lean_object* l_Tower_Iteration_stageGroup___redArg___lam__0___closed__0;
LEAN_EXPORT lean_object* l_Tower_Iteration_FixedFactor_ctorIdx(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Iteration_stageGroup___redArg___lam__1___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Tower_Recurrence_0__Tower_Iteration_extra_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Iteration_stageGroup___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Field_toDivisionRing___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Iteration_tower___redArg(lean_object*, lean_object*);
lean_object* l_Prod_instDivInvMonoid___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Iteration_stageGroup___redArg___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Prod_subNegMonoid___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Iteration_Start_ctorIdx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Pi_group___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Iteration_FixedFactor_ctorIdx___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Iteration_dim___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Iteration_tower___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Iteration_FinGroup_ctorIdx___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Iteration_rank(lean_object*);
lean_object* l_Multiplicative_divInvMonoid___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Iteration_Block_ctorIdx___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Iteration_Recurrence_ctorIdx___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Iteration_stageGroup___redArg___lam__1(lean_object*, lean_object*);
lean_object* l_Monoid_toMulOneClass___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Iteration_FinGroup_ctorIdx(lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Iteration_tower(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Tower_Recurrence_0__Tower_Iteration_extra_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Iteration_dim(lean_object*);
static lean_object* l_Tower_Iteration_stageGroup___redArg___lam__0___closed__1;
lean_object* l_Ring_toAddCommGroup___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Iteration_stageGroup___redArg___lam__0___boxed(lean_object*);
uint8_t lean_nat_dec_le(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Iteration_Recurrence_ctorIdx(lean_object*, lean_object*, lean_object*);
lean_object* l_MulAut_instGroup___redArg(lean_object*);
lean_object* l_ZMod_instField___redArg(lean_object*);
lean_object* l_Pi_addCommGroup___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Iteration_stageGroup___redArg___lam__0(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Iteration_extra(lean_object* x_1) {
_start:
{
lean_object* x_2; uint8_t x_3; 
x_2 = lean_unsigned_to_nat(0u);
x_3 = lean_nat_dec_eq(x_1, x_2);
if (x_3 == 1)
{
lean_object* x_4; 
x_4 = lean_unsigned_to_nat(1u);
return x_4;
}
else
{
lean_object* x_5; lean_object* x_6; lean_object* x_7; 
x_5 = lean_unsigned_to_nat(1u);
x_6 = lean_nat_sub(x_1, x_5);
x_7 = lean_nat_add(x_6, x_5);
lean_dec(x_6);
return x_7;
}
}
}
LEAN_EXPORT lean_object* l_Tower_Iteration_extra___boxed(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = l_Tower_Iteration_extra(x_1);
lean_dec(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_Tower_Iteration_copies(lean_object* x_1) {
_start:
{
lean_object* x_2; uint8_t x_3; 
x_2 = lean_unsigned_to_nat(0u);
x_3 = lean_nat_dec_eq(x_1, x_2);
if (x_3 == 1)
{
lean_object* x_4; 
x_4 = lean_unsigned_to_nat(4u);
return x_4;
}
else
{
lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; 
x_5 = lean_unsigned_to_nat(1u);
x_6 = lean_nat_sub(x_1, x_5);
x_7 = lean_unsigned_to_nat(4u);
x_8 = l_Tower_Iteration_extra(x_6);
lean_dec(x_6);
x_9 = lean_nat_add(x_7, x_8);
lean_dec(x_8);
return x_9;
}
}
}
LEAN_EXPORT lean_object* l_Tower_Iteration_copies___boxed(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = l_Tower_Iteration_copies(x_1);
lean_dec(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_Tower_Iteration_dim(lean_object* x_1) {
_start:
{
lean_object* x_2; uint8_t x_3; 
x_2 = lean_unsigned_to_nat(0u);
x_3 = lean_nat_dec_eq(x_1, x_2);
if (x_3 == 1)
{
lean_object* x_4; 
x_4 = lean_unsigned_to_nat(4u);
return x_4;
}
else
{
lean_object* x_5; lean_object* x_6; lean_object* x_7; 
x_5 = lean_unsigned_to_nat(1u);
x_6 = lean_nat_sub(x_1, x_5);
x_7 = l_Tower_Iteration_copies(x_6);
lean_dec(x_6);
return x_7;
}
}
}
LEAN_EXPORT lean_object* l_Tower_Iteration_dim___boxed(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = l_Tower_Iteration_dim(x_1);
lean_dec(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_Tower_Iteration_rank(lean_object* x_1) {
_start:
{
lean_object* x_2; uint8_t x_3; 
x_2 = lean_unsigned_to_nat(1u);
x_3 = lean_nat_dec_le(x_1, x_2);
if (x_3 == 0)
{
lean_object* x_4; uint8_t x_5; 
x_4 = lean_unsigned_to_nat(2u);
x_5 = lean_nat_dec_eq(x_1, x_4);
if (x_5 == 0)
{
lean_object* x_6; lean_object* x_7; 
x_6 = lean_unsigned_to_nat(3u);
x_7 = lean_nat_add(x_1, x_6);
return x_7;
}
else
{
lean_object* x_8; 
x_8 = lean_unsigned_to_nat(6u);
return x_8;
}
}
else
{
lean_object* x_9; 
x_9 = lean_unsigned_to_nat(5u);
return x_9;
}
}
}
LEAN_EXPORT lean_object* l_Tower_Iteration_rank___boxed(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = l_Tower_Iteration_rank(x_1);
lean_dec(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l___private_Tower_Recurrence_0__Tower_Iteration_extra_match__1_splitter___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; uint8_t x_5; 
x_4 = lean_unsigned_to_nat(0u);
x_5 = lean_nat_dec_eq(x_1, x_4);
if (x_5 == 1)
{
lean_dec(x_3);
lean_inc(x_2);
return x_2;
}
else
{
lean_object* x_6; lean_object* x_7; lean_object* x_8; 
x_6 = lean_unsigned_to_nat(1u);
x_7 = lean_nat_sub(x_1, x_6);
x_8 = lean_apply_1(x_3, x_7);
return x_8;
}
}
}
LEAN_EXPORT lean_object* l___private_Tower_Recurrence_0__Tower_Iteration_extra_match__1_splitter(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = l___private_Tower_Recurrence_0__Tower_Iteration_extra_match__1_splitter___redArg(x_2, x_3, x_4);
return x_5;
}
}
LEAN_EXPORT lean_object* l___private_Tower_Recurrence_0__Tower_Iteration_extra_match__1_splitter___redArg___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; 
x_4 = l___private_Tower_Recurrence_0__Tower_Iteration_extra_match__1_splitter___redArg(x_1, x_2, x_3);
lean_dec(x_2);
lean_dec(x_1);
return x_4;
}
}
LEAN_EXPORT lean_object* l___private_Tower_Recurrence_0__Tower_Iteration_extra_match__1_splitter___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = l___private_Tower_Recurrence_0__Tower_Iteration_extra_match__1_splitter(x_1, x_2, x_3, x_4);
lean_dec(x_3);
lean_dec(x_2);
return x_5;
}
}
LEAN_EXPORT lean_object* l_Tower_Iteration_FixedFactor_ctorIdx(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6) {
_start:
{
lean_object* x_7; 
x_7 = lean_unsigned_to_nat(0u);
return x_7;
}
}
LEAN_EXPORT lean_object* l_Tower_Iteration_FixedFactor_ctorIdx___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6) {
_start:
{
lean_object* x_7; 
x_7 = l_Tower_Iteration_FixedFactor_ctorIdx(x_1, x_2, x_3, x_4, x_5, x_6);
lean_dec_ref(x_6);
lean_dec_ref(x_5);
lean_dec_ref(x_4);
lean_dec_ref(x_1);
return x_7;
}
}
LEAN_EXPORT lean_object* l_Tower_Iteration_Start_ctorIdx(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6, lean_object* x_7) {
_start:
{
lean_object* x_8; 
x_8 = lean_unsigned_to_nat(0u);
return x_8;
}
}
LEAN_EXPORT lean_object* l_Tower_Iteration_Start_ctorIdx___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6, lean_object* x_7) {
_start:
{
lean_object* x_8; 
x_8 = l_Tower_Iteration_Start_ctorIdx(x_1, x_2, x_3, x_4, x_5, x_6, x_7);
lean_dec_ref(x_7);
lean_dec_ref(x_6);
lean_dec_ref(x_5);
lean_dec_ref(x_4);
return x_8;
}
}
LEAN_EXPORT lean_object* l_Tower_Iteration_Block_ctorIdx(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = lean_unsigned_to_nat(0u);
return x_3;
}
}
LEAN_EXPORT lean_object* l_Tower_Iteration_Block_ctorIdx___boxed(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = l_Tower_Iteration_Block_ctorIdx(x_1, x_2);
lean_dec_ref(x_2);
lean_dec(x_1);
return x_3;
}
}
LEAN_EXPORT lean_object* l_Tower_Iteration_Recurrence_ctorIdx(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; 
x_4 = lean_unsigned_to_nat(0u);
return x_4;
}
}
LEAN_EXPORT lean_object* l_Tower_Iteration_Recurrence_ctorIdx___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; 
x_4 = l_Tower_Iteration_Recurrence_ctorIdx(x_1, x_2, x_3);
lean_dec_ref(x_3);
lean_dec_ref(x_2);
return x_4;
}
}
static lean_object* _init_l_Tower_Iteration_stageGroup___redArg___lam__0___closed__0() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = lean_unsigned_to_nat(2u);
x_2 = l_ZMod_instField___redArg(x_1);
return x_2;
}
}
static lean_object* _init_l_Tower_Iteration_stageGroup___redArg___lam__0___closed__1() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = l_Tower_Iteration_stageGroup___redArg___lam__0___closed__0;
x_2 = l_Field_toDivisionRing___redArg(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_Tower_Iteration_stageGroup___redArg___lam__0(lean_object* x_1) {
_start:
{
lean_object* x_2; lean_object* x_3; lean_object* x_4; 
x_2 = l_Tower_Iteration_stageGroup___redArg___lam__0___closed__1;
x_3 = lean_ctor_get(x_2, 0);
lean_inc_ref(x_3);
x_4 = l_Ring_toAddCommGroup___redArg(x_3);
return x_4;
}
}
LEAN_EXPORT lean_object* l_Tower_Iteration_stageGroup___redArg___lam__1(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; 
x_3 = l_Pi_addCommGroup___redArg(x_1);
x_4 = l_Tower_Iteration_stageGroup___redArg___lam__0___closed__1;
x_5 = lean_ctor_get(x_4, 0);
lean_inc_ref(x_5);
x_6 = l_Ring_toAddCommGroup___redArg(x_5);
x_7 = l_Prod_subNegMonoid___redArg(x_3, x_6);
x_8 = l_Multiplicative_divInvMonoid___redArg(x_7);
return x_8;
}
}
LEAN_EXPORT lean_object* l_Tower_Iteration_stageGroup___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5) {
_start:
{
lean_object* x_6; lean_object* x_7; uint8_t x_8; 
x_6 = l_Prod_instDivInvMonoid___redArg(x_1, x_3);
x_7 = lean_unsigned_to_nat(0u);
x_8 = lean_nat_dec_eq(x_5, x_7);
if (x_8 == 1)
{
lean_dec_ref(x_4);
lean_dec_ref(x_2);
return x_6;
}
else
{
lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; lean_object* x_13; lean_object* x_14; lean_object* x_15; lean_object* x_16; lean_object* x_17; lean_object* x_18; lean_object* x_19; lean_object* x_20; 
lean_dec_ref(x_6);
x_9 = lean_alloc_closure((void*)(l_Tower_Iteration_stageGroup___redArg___lam__0___boxed), 1, 0);
x_10 = lean_alloc_closure((void*)(l_Tower_Iteration_stageGroup___redArg___lam__1___boxed), 2, 1);
lean_closure_set(x_10, 0, x_9);
x_11 = l_Pi_group___redArg(x_10);
x_12 = lean_ctor_get(x_4, 0);
lean_inc_ref(x_12);
lean_dec_ref(x_4);
x_13 = lean_unsigned_to_nat(1u);
x_14 = lean_nat_sub(x_5, x_13);
x_15 = lean_apply_1(x_12, x_14);
x_16 = lean_ctor_get(x_15, 0);
lean_inc_ref(x_16);
x_17 = lean_ctor_get(x_15, 1);
lean_inc_ref(x_17);
lean_dec_ref(x_15);
x_18 = lean_alloc_closure((void*)(l_Tower_diagonal___redArg___lam__2), 2, 1);
lean_closure_set(x_18, 0, x_17);
x_19 = l_SemidirectProduct_instGroup___redArg(x_11, x_16, x_18);
lean_dec_ref(x_16);
lean_dec_ref(x_11);
x_20 = l_Prod_instDivInvMonoid___redArg(x_2, x_19);
return x_20;
}
}
}
LEAN_EXPORT lean_object* l_Tower_Iteration_stageGroup(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6, lean_object* x_7, lean_object* x_8) {
_start:
{
lean_object* x_9; 
x_9 = l_Tower_Iteration_stageGroup___redArg(x_4, x_5, x_6, x_7, x_8);
return x_9;
}
}
LEAN_EXPORT lean_object* l_Tower_Iteration_stageGroup___redArg___lam__0___boxed(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = l_Tower_Iteration_stageGroup___redArg___lam__0(x_1);
lean_dec(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_Tower_Iteration_stageGroup___redArg___lam__1___boxed(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = l_Tower_Iteration_stageGroup___redArg___lam__1(x_1, x_2);
lean_dec(x_2);
return x_3;
}
}
LEAN_EXPORT lean_object* l_Tower_Iteration_stageGroup___redArg___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5) {
_start:
{
lean_object* x_6; 
x_6 = l_Tower_Iteration_stageGroup___redArg(x_1, x_2, x_3, x_4, x_5);
lean_dec(x_5);
return x_6;
}
}
LEAN_EXPORT lean_object* l_Tower_Iteration_stageGroup___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6, lean_object* x_7, lean_object* x_8) {
_start:
{
lean_object* x_9; 
x_9 = l_Tower_Iteration_stageGroup(x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8);
lean_dec(x_8);
return x_9;
}
}
LEAN_EXPORT lean_object* l_Tower_Iteration_FinGroup_ctorIdx(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = lean_unsigned_to_nat(0u);
return x_2;
}
}
LEAN_EXPORT lean_object* l_Tower_Iteration_FinGroup_ctorIdx___boxed(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = l_Tower_Iteration_FinGroup_ctorIdx(x_1);
lean_dec_ref(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_Tower_Iteration_tower___redArg(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; uint8_t x_4; 
x_3 = lean_unsigned_to_nat(0u);
x_4 = lean_nat_dec_eq(x_2, x_3);
if (x_4 == 1)
{
lean_inc_ref(x_1);
return x_1;
}
else
{
lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; 
x_5 = lean_unsigned_to_nat(1u);
x_6 = lean_nat_sub(x_2, x_5);
x_7 = l_Tower_Iteration_tower___redArg(x_1, x_6);
lean_dec(x_6);
x_8 = lean_ctor_get(x_7, 0);
lean_inc_ref(x_8);
lean_dec_ref(x_7);
x_9 = l_Monoid_toMulOneClass___redArg(x_8);
lean_dec_ref(x_8);
x_10 = lean_ctor_get(x_9, 1);
lean_inc(x_10);
lean_dec_ref(x_9);
x_11 = l_MulAut_instGroup___redArg(x_10);
return x_11;
}
}
}
LEAN_EXPORT lean_object* l_Tower_Iteration_tower(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = l_Tower_Iteration_tower___redArg(x_2, x_4);
return x_5;
}
}
LEAN_EXPORT lean_object* l_Tower_Iteration_tower___redArg___boxed(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = l_Tower_Iteration_tower___redArg(x_1, x_2);
lean_dec(x_2);
lean_dec_ref(x_1);
return x_3;
}
}
LEAN_EXPORT lean_object* l_Tower_Iteration_tower___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = l_Tower_Iteration_tower(x_1, x_2, x_3, x_4);
lean_dec(x_4);
lean_dec_ref(x_2);
return x_5;
}
}
lean_object* initialize_Init(uint8_t builtin, lean_object*);
lean_object* initialize_Tower_Split(uint8_t builtin, lean_object*);
lean_object* initialize_Tower_Variable(uint8_t builtin, lean_object*);
lean_object* initialize_Tower_Limit(uint8_t builtin, lean_object*);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Tower_Recurrence(uint8_t builtin, lean_object* w) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Tower_Split(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Tower_Variable(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Tower_Limit(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Tower_Iteration_stageGroup___redArg___lam__0___closed__0 = _init_l_Tower_Iteration_stageGroup___redArg___lam__0___closed__0();
lean_mark_persistent(l_Tower_Iteration_stageGroup___redArg___lam__0___closed__0);
l_Tower_Iteration_stageGroup___redArg___lam__0___closed__1 = _init_l_Tower_Iteration_stageGroup___redArg___lam__0___closed__1();
lean_mark_persistent(l_Tower_Iteration_stageGroup___redArg___lam__0___closed__1);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
