// Lean compiler output
// Module: Tower.Limit
// Imports: Init Mathlib.Algebra.Group.Action.End Mathlib.Data.Finite.Prod Mathlib.Algebra.Colimit.DirectLimit Mathlib.GroupTheory.Subgroup.Center Mathlib.GroupTheory.Perm.Basic Mathlib.Data.Finite.Sum Mathlib.Data.Finite.Card Mathlib.Data.Countable.Basic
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
lean_object* l_Monoid_toMulAction___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Limit_transition___redArg___lam__1(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_MonoidHom_prod___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Limit_transition___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Tower_Limit_0__Tower_Limit_Exhaustion_partialProd_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Equiv_Perm_sumCongrHom___lam__0(lean_object*);
LEAN_EXPORT lean_object* l___private_Tower_Limit_0__Tower_Limit_Exhaustion_partialProd_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Limit_regular___redArg___lam__0(lean_object*);
lean_object* l_MulAction_toPerm___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Tower_Limit_0__Tower_Limit_Exhaustion_partialProd_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Limit_regular___redArg(lean_object*);
lean_object* l_Nat_leRecOn___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Limit_stage___redArg___lam__0(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Limit_regular(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Limit_transition(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Limit_stage___redArg(lean_object*);
lean_object* l_Equiv_symm___redArg(lean_object*);
static lean_object* l_Tower_Limit_regular___redArg___lam__0___closed__0;
lean_object* l_MulAut_conj___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Limit_step___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Limit_transition___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Limit_transition___redArg___lam__1___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Limit_stage___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_MonoidHom_comp___redArg(lean_object*, lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Limit_regular___redArg___lam__0___boxed(lean_object*);
lean_object* l_Equiv_refl(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Limit_step(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Limit_Exhaustion_ctorIdx(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Limit_Exhaustion_ctorIdx___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Limit_stage(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Tower_Limit_0__Tower_Limit_Exhaustion_partialProd_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* l_Tower_Limit_regular___redArg___closed__0;
LEAN_EXPORT lean_object* l_Tower_Limit_step___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; 
lean_inc(x_3);
x_4 = lean_apply_1(x_1, x_3);
x_5 = lean_apply_1(x_2, x_3);
x_6 = l_Equiv_symm___redArg(x_5);
x_7 = lean_ctor_get(x_6, 0);
lean_inc(x_7);
lean_dec_ref(x_6);
x_8 = l_MulAut_conj___redArg(x_4);
lean_dec_ref(x_4);
x_9 = l_MonoidHom_comp___redArg(x_7, x_8);
return x_9;
}
}
LEAN_EXPORT lean_object* l_Tower_Limit_step(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = l_Tower_Limit_step___redArg(x_2, x_3, x_4);
return x_5;
}
}
LEAN_EXPORT lean_object* l_Tower_Limit_transition___redArg___lam__0(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; lean_object* x_6; 
x_5 = l_Tower_Limit_step___redArg(x_1, x_2, x_3);
x_6 = lean_apply_1(x_5, x_4);
return x_6;
}
}
LEAN_EXPORT lean_object* l_Tower_Limit_transition___redArg___lam__1(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = l_Nat_leRecOn___redArg(x_1, x_2, x_3, x_4);
return x_5;
}
}
LEAN_EXPORT lean_object* l_Tower_Limit_transition___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; lean_object* x_6; 
x_5 = lean_alloc_closure((void*)(l_Tower_Limit_transition___redArg___lam__0), 4, 2);
lean_closure_set(x_5, 0, x_1);
lean_closure_set(x_5, 1, x_2);
x_6 = lean_alloc_closure((void*)(l_Tower_Limit_transition___redArg___lam__1___boxed), 4, 3);
lean_closure_set(x_6, 0, x_3);
lean_closure_set(x_6, 1, x_4);
lean_closure_set(x_6, 2, x_5);
return x_6;
}
}
LEAN_EXPORT lean_object* l_Tower_Limit_transition(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6) {
_start:
{
lean_object* x_7; 
x_7 = l_Tower_Limit_transition___redArg(x_2, x_3, x_4, x_5);
return x_7;
}
}
LEAN_EXPORT lean_object* l_Tower_Limit_transition___redArg___lam__1___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = l_Tower_Limit_transition___redArg___lam__1(x_1, x_2, x_3, x_4);
lean_dec(x_2);
return x_5;
}
}
LEAN_EXPORT lean_object* l_Tower_Limit_stage___redArg___lam__0(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(x_3, 0, x_1);
lean_ctor_set(x_3, 1, x_2);
return x_3;
}
}
LEAN_EXPORT lean_object* l_Tower_Limit_stage___redArg(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = lean_alloc_closure((void*)(l_Tower_Limit_stage___redArg___lam__0), 2, 1);
lean_closure_set(x_2, 0, x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_Tower_Limit_stage(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = l_Tower_Limit_stage___redArg(x_4);
return x_5;
}
}
LEAN_EXPORT lean_object* l_Tower_Limit_stage___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = l_Tower_Limit_stage(x_1, x_2, x_3, x_4);
lean_dec_ref(x_3);
lean_dec_ref(x_2);
return x_5;
}
}
static lean_object* _init_l_Tower_Limit_regular___redArg___lam__0___closed__0() {
_start:
{
lean_object* x_1; 
x_1 = l_Equiv_refl(lean_box(0));
return x_1;
}
}
LEAN_EXPORT lean_object* l_Tower_Limit_regular___redArg___lam__0(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = l_Tower_Limit_regular___redArg___lam__0___closed__0;
return x_2;
}
}
static lean_object* _init_l_Tower_Limit_regular___redArg___closed__0() {
_start:
{
lean_object* x_1; 
x_1 = lean_alloc_closure((void*)(l_Equiv_Perm_sumCongrHom___lam__0), 1, 0);
return x_1;
}
}
LEAN_EXPORT lean_object* l_Tower_Limit_regular___redArg(lean_object* x_1) {
_start:
{
lean_object* x_2; lean_object* x_3; lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; 
x_2 = lean_ctor_get(x_1, 0);
x_3 = lean_alloc_closure((void*)(l_Tower_Limit_regular___redArg___lam__0___boxed), 1, 0);
x_4 = l_Tower_Limit_regular___redArg___closed__0;
x_5 = l_Monoid_toMulAction___redArg(x_2);
x_6 = lean_alloc_closure((void*)(l_MulAction_toPerm___boxed), 5, 4);
lean_closure_set(x_6, 0, lean_box(0));
lean_closure_set(x_6, 1, lean_box(0));
lean_closure_set(x_6, 2, x_1);
lean_closure_set(x_6, 3, x_5);
x_7 = l_MonoidHom_prod___redArg(x_6, x_3);
x_8 = l_MonoidHom_comp___redArg(x_4, x_7);
return x_8;
}
}
LEAN_EXPORT lean_object* l_Tower_Limit_regular(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = l_Tower_Limit_regular___redArg(x_2);
return x_3;
}
}
LEAN_EXPORT lean_object* l_Tower_Limit_regular___redArg___lam__0___boxed(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = l_Tower_Limit_regular___redArg___lam__0(x_1);
lean_dec(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_Tower_Limit_Exhaustion_ctorIdx(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; 
x_4 = lean_unsigned_to_nat(0u);
return x_4;
}
}
LEAN_EXPORT lean_object* l_Tower_Limit_Exhaustion_ctorIdx___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; 
x_4 = l_Tower_Limit_Exhaustion_ctorIdx(x_1, x_2, x_3);
lean_dec_ref(x_3);
lean_dec_ref(x_2);
return x_4;
}
}
LEAN_EXPORT lean_object* l___private_Tower_Limit_0__Tower_Limit_Exhaustion_partialProd_match__1_splitter___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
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
LEAN_EXPORT lean_object* l___private_Tower_Limit_0__Tower_Limit_Exhaustion_partialProd_match__1_splitter(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = l___private_Tower_Limit_0__Tower_Limit_Exhaustion_partialProd_match__1_splitter___redArg(x_2, x_3, x_4);
return x_5;
}
}
LEAN_EXPORT lean_object* l___private_Tower_Limit_0__Tower_Limit_Exhaustion_partialProd_match__1_splitter___redArg___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; 
x_4 = l___private_Tower_Limit_0__Tower_Limit_Exhaustion_partialProd_match__1_splitter___redArg(x_1, x_2, x_3);
lean_dec(x_2);
lean_dec(x_1);
return x_4;
}
}
LEAN_EXPORT lean_object* l___private_Tower_Limit_0__Tower_Limit_Exhaustion_partialProd_match__1_splitter___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = l___private_Tower_Limit_0__Tower_Limit_Exhaustion_partialProd_match__1_splitter(x_1, x_2, x_3, x_4);
lean_dec(x_3);
lean_dec(x_2);
return x_5;
}
}
lean_object* initialize_Init(uint8_t builtin, lean_object*);
lean_object* initialize_Mathlib_Algebra_Group_Action_End(uint8_t builtin, lean_object*);
lean_object* initialize_Mathlib_Data_Finite_Prod(uint8_t builtin, lean_object*);
lean_object* initialize_Mathlib_Algebra_Colimit_DirectLimit(uint8_t builtin, lean_object*);
lean_object* initialize_Mathlib_GroupTheory_Subgroup_Center(uint8_t builtin, lean_object*);
lean_object* initialize_Mathlib_GroupTheory_Perm_Basic(uint8_t builtin, lean_object*);
lean_object* initialize_Mathlib_Data_Finite_Sum(uint8_t builtin, lean_object*);
lean_object* initialize_Mathlib_Data_Finite_Card(uint8_t builtin, lean_object*);
lean_object* initialize_Mathlib_Data_Countable_Basic(uint8_t builtin, lean_object*);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Tower_Limit(uint8_t builtin, lean_object* w) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Mathlib_Algebra_Group_Action_End(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Mathlib_Data_Finite_Prod(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Mathlib_Algebra_Colimit_DirectLimit(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Mathlib_GroupTheory_Subgroup_Center(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Mathlib_GroupTheory_Perm_Basic(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Mathlib_Data_Finite_Sum(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Mathlib_Data_Finite_Card(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Mathlib_Data_Countable_Basic(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Tower_Limit_regular___redArg___lam__0___closed__0 = _init_l_Tower_Limit_regular___redArg___lam__0___closed__0();
lean_mark_persistent(l_Tower_Limit_regular___redArg___lam__0___closed__0);
l_Tower_Limit_regular___redArg___closed__0 = _init_l_Tower_Limit_regular___redArg___closed__0();
lean_mark_persistent(l_Tower_Limit_regular___redArg___closed__0);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
