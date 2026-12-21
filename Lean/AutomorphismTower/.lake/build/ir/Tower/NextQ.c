// Lean compiler output
// Module: Tower.NextQ
// Imports: Init Tower.Next Tower.CoordinateChange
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
static lean_object* l_Tower_Aux_jQline___redArg___closed__1;
static lean_object* l_Tower_Aux_jQline___redArg___closed__0;
lean_object* l_Field_toDivisionRing___redArg(lean_object*);
lean_object* l_Multiplicative_mulOneClass___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Aux_jQline___redArg(lean_object*, lean_object*, lean_object*);
lean_object* l_Ring_toAddGroupWithOne___redArg(lean_object*);
lean_object* l_AddMonoid_toAddZeroClass___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Aux_jQline___redArg___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Aux_jQline(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_MonoidHom_comp___redArg(lean_object*, lean_object*);
lean_object* l_Prod_instMulOneClass___redArg(lean_object*, lean_object*);
lean_object* l_MonoidHom_inr___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Aux_jQline___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_ZMod_instField___redArg(lean_object*);
lean_object* l_Tower_Aux_jQ___redArg(lean_object*, lean_object*, lean_object*);
static lean_object* _init_l_Tower_Aux_jQline___redArg___closed__0() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = lean_unsigned_to_nat(2u);
x_2 = l_ZMod_instField___redArg(x_1);
return x_2;
}
}
static lean_object* _init_l_Tower_Aux_jQline___redArg___closed__1() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = l_Tower_Aux_jQline___redArg___closed__0;
x_2 = l_Field_toDivisionRing___redArg(x_1);
return x_2;
}
}
LEAN_EXPORT lean_object* l_Tower_Aux_jQline___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; lean_object* x_13; lean_object* x_14; 
x_4 = l_Tower_Aux_jQline___redArg___closed__1;
x_5 = lean_ctor_get(x_4, 0);
lean_inc_ref(x_5);
x_6 = l_Ring_toAddGroupWithOne___redArg(x_5);
x_7 = lean_ctor_get(x_6, 1);
lean_inc_ref(x_7);
lean_dec_ref(x_6);
x_8 = lean_ctor_get(x_7, 1);
lean_inc_ref(x_8);
lean_dec_ref(x_7);
x_9 = l_AddMonoid_toAddZeroClass___redArg(x_8);
lean_dec_ref(x_8);
x_10 = l_Multiplicative_mulOneClass___redArg(x_9);
lean_inc_ref(x_10);
x_11 = l_Prod_instMulOneClass___redArg(x_10, x_10);
x_12 = l_Tower_Aux_jQ___redArg(x_1, x_2, x_3);
x_13 = l_MonoidHom_inr___redArg(x_11);
x_14 = l_MonoidHom_comp___redArg(x_12, x_13);
return x_14;
}
}
LEAN_EXPORT lean_object* l_Tower_Aux_jQline(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6, lean_object* x_7, lean_object* x_8) {
_start:
{
lean_object* x_9; 
x_9 = l_Tower_Aux_jQline___redArg(x_3, x_4, x_8);
return x_9;
}
}
LEAN_EXPORT lean_object* l_Tower_Aux_jQline___redArg___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; 
x_4 = l_Tower_Aux_jQline___redArg(x_1, x_2, x_3);
lean_dec_ref(x_1);
return x_4;
}
}
LEAN_EXPORT lean_object* l_Tower_Aux_jQline___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6, lean_object* x_7, lean_object* x_8) {
_start:
{
lean_object* x_9; 
x_9 = l_Tower_Aux_jQline(x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8);
lean_dec(x_7);
lean_dec_ref(x_5);
lean_dec_ref(x_3);
return x_9;
}
}
lean_object* initialize_Init(uint8_t builtin, lean_object*);
lean_object* initialize_Tower_Next(uint8_t builtin, lean_object*);
lean_object* initialize_Tower_CoordinateChange(uint8_t builtin, lean_object*);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Tower_NextQ(uint8_t builtin, lean_object* w) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Tower_Next(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Tower_CoordinateChange(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Tower_Aux_jQline___redArg___closed__0 = _init_l_Tower_Aux_jQline___redArg___closed__0();
lean_mark_persistent(l_Tower_Aux_jQline___redArg___closed__0);
l_Tower_Aux_jQline___redArg___closed__1 = _init_l_Tower_Aux_jQline___redArg___closed__1();
lean_mark_persistent(l_Tower_Aux_jQline___redArg___closed__1);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
