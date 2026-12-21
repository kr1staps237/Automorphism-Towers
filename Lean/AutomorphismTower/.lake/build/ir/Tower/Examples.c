// Lean compiler output
// Module: Tower.Examples
// Imports: Init Tower.Orders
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
lean_object* l_Tower_Iteration_copies(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Compute_columns___boxed(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Compute_columns(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Compute_order___boxed(lean_object*);
LEAN_EXPORT lean_object* l___private_Tower_Examples_0__Tower_Compute_columns_match__1_splitter___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Tower_Examples_0__Tower_Compute_columns_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*);
lean_object* lean_nat_pow(lean_object*, lean_object*);
uint8_t lean_nat_dec_eq(lean_object*, lean_object*);
lean_object* l_Tower_Estimate_h(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Compute_order(lean_object*);
lean_object* lean_nat_sub(lean_object*, lean_object*);
lean_object* lean_nat_mul(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Tower_Examples_0__Tower_Compute_columns_match__1_splitter___boxed(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Compute_aux___boxed(lean_object*);
lean_object* l_Tower_Iteration_dim(lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l___private_Tower_Examples_0__Tower_Compute_columns_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Compute_aux(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Compute_columns(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; uint8_t x_4; 
x_3 = lean_unsigned_to_nat(0u);
x_4 = lean_nat_dec_eq(x_2, x_3);
if (x_4 == 1)
{
lean_object* x_5; 
x_5 = lean_unsigned_to_nat(1u);
return x_5;
}
else
{
lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; lean_object* x_13; 
x_6 = lean_unsigned_to_nat(1u);
x_7 = lean_nat_sub(x_2, x_6);
x_8 = l_Tower_Compute_columns(x_1, x_7);
x_9 = lean_unsigned_to_nat(2u);
x_10 = lean_nat_pow(x_9, x_1);
x_11 = lean_nat_pow(x_9, x_7);
lean_dec(x_7);
x_12 = lean_nat_sub(x_10, x_11);
lean_dec(x_11);
lean_dec(x_10);
x_13 = lean_nat_mul(x_8, x_12);
lean_dec(x_12);
lean_dec(x_8);
return x_13;
}
}
}
LEAN_EXPORT lean_object* l_Tower_Compute_columns___boxed(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; 
x_3 = l_Tower_Compute_columns(x_1, x_2);
lean_dec(x_2);
lean_dec(x_1);
return x_3;
}
}
LEAN_EXPORT lean_object* l___private_Tower_Examples_0__Tower_Compute_columns_match__1_splitter___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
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
LEAN_EXPORT lean_object* l___private_Tower_Examples_0__Tower_Compute_columns_match__1_splitter(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = l___private_Tower_Examples_0__Tower_Compute_columns_match__1_splitter___redArg(x_2, x_3, x_4);
return x_5;
}
}
LEAN_EXPORT lean_object* l___private_Tower_Examples_0__Tower_Compute_columns_match__1_splitter___redArg___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; 
x_4 = l___private_Tower_Examples_0__Tower_Compute_columns_match__1_splitter___redArg(x_1, x_2, x_3);
lean_dec(x_2);
lean_dec(x_1);
return x_4;
}
}
LEAN_EXPORT lean_object* l___private_Tower_Examples_0__Tower_Compute_columns_match__1_splitter___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4) {
_start:
{
lean_object* x_5; 
x_5 = l___private_Tower_Examples_0__Tower_Compute_columns_match__1_splitter(x_1, x_2, x_3, x_4);
lean_dec(x_3);
lean_dec(x_2);
return x_5;
}
}
LEAN_EXPORT lean_object* l_Tower_Compute_aux(lean_object* x_1) {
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
lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; lean_object* x_13; lean_object* x_14; lean_object* x_15; lean_object* x_16; lean_object* x_17; lean_object* x_18; 
x_5 = lean_unsigned_to_nat(1u);
x_6 = lean_nat_sub(x_1, x_5);
x_7 = lean_unsigned_to_nat(2u);
x_8 = l_Tower_Iteration_dim(x_6);
x_9 = lean_unsigned_to_nat(3u);
x_10 = l_Tower_Estimate_h(x_6);
x_11 = lean_nat_add(x_9, x_10);
lean_dec(x_10);
x_12 = lean_nat_mul(x_8, x_11);
lean_dec(x_11);
x_13 = lean_nat_add(x_5, x_12);
lean_dec(x_12);
x_14 = lean_nat_pow(x_7, x_13);
lean_dec(x_13);
x_15 = l_Tower_Compute_columns(x_8, x_8);
lean_dec(x_8);
x_16 = lean_nat_mul(x_14, x_15);
lean_dec(x_15);
lean_dec(x_14);
x_17 = l_Tower_Compute_aux(x_6);
lean_dec(x_6);
x_18 = lean_nat_mul(x_16, x_17);
lean_dec(x_17);
lean_dec(x_16);
return x_18;
}
}
}
LEAN_EXPORT lean_object* l_Tower_Compute_aux___boxed(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = l_Tower_Compute_aux(x_1);
lean_dec(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_Tower_Compute_order(lean_object* x_1) {
_start:
{
lean_object* x_2; uint8_t x_3; 
x_2 = lean_unsigned_to_nat(0u);
x_3 = lean_nat_dec_eq(x_1, x_2);
if (x_3 == 1)
{
lean_object* x_4; 
x_4 = lean_unsigned_to_nat(9461760u);
return x_4;
}
else
{
lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; lean_object* x_13; lean_object* x_14; lean_object* x_15; lean_object* x_16; lean_object* x_17; lean_object* x_18; lean_object* x_19; lean_object* x_20; lean_object* x_21; uint8_t x_22; 
x_5 = lean_unsigned_to_nat(1u);
x_6 = lean_nat_sub(x_1, x_5);
x_7 = lean_unsigned_to_nat(554400u);
x_8 = lean_unsigned_to_nat(2u);
x_9 = l_Tower_Iteration_dim(x_6);
x_10 = lean_nat_add(x_9, x_5);
x_11 = l_Tower_Iteration_copies(x_6);
x_12 = lean_nat_mul(x_10, x_11);
lean_dec(x_11);
lean_dec(x_10);
x_13 = lean_unsigned_to_nat(3u);
x_14 = l_Tower_Estimate_h(x_6);
x_15 = lean_nat_add(x_13, x_14);
lean_dec(x_14);
x_16 = lean_nat_mul(x_9, x_15);
lean_dec(x_15);
x_17 = lean_nat_add(x_12, x_16);
lean_dec(x_16);
lean_dec(x_12);
x_18 = lean_nat_pow(x_8, x_17);
lean_dec(x_17);
x_19 = lean_nat_mul(x_7, x_18);
lean_dec(x_18);
x_20 = l_Tower_Compute_columns(x_9, x_9);
lean_dec(x_9);
x_21 = lean_nat_mul(x_19, x_20);
lean_dec(x_20);
lean_dec(x_19);
x_22 = lean_nat_dec_eq(x_6, x_2);
if (x_22 == 0)
{
lean_object* x_23; lean_object* x_24; lean_object* x_25; lean_object* x_26; 
x_23 = lean_unsigned_to_nat(32u);
x_24 = l_Tower_Compute_aux(x_6);
lean_dec(x_6);
x_25 = lean_nat_mul(x_23, x_24);
lean_dec(x_24);
x_26 = lean_nat_mul(x_21, x_25);
lean_dec(x_25);
lean_dec(x_21);
return x_26;
}
else
{
lean_object* x_27; lean_object* x_28; 
lean_dec(x_6);
x_27 = lean_unsigned_to_nat(64u);
x_28 = lean_nat_mul(x_21, x_27);
lean_dec(x_21);
return x_28;
}
}
}
}
LEAN_EXPORT lean_object* l_Tower_Compute_order___boxed(lean_object* x_1) {
_start:
{
lean_object* x_2; 
x_2 = l_Tower_Compute_order(x_1);
lean_dec(x_1);
return x_2;
}
}
lean_object* initialize_Init(uint8_t builtin, lean_object*);
lean_object* initialize_Tower_Orders(uint8_t builtin, lean_object*);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Tower_Examples(uint8_t builtin, lean_object* w) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Tower_Orders(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
