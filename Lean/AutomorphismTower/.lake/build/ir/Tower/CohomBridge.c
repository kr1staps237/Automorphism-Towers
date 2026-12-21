// Lean compiler output
// Module: Tower.CohomBridge
// Imports: Init Tower.Cohom Tower.Graph Tower.Shears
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
static lean_object* l_Tower_Cohom_b___closed__2;
lean_object* l_Field_toDivisionRing___redArg(lean_object*);
lean_object* l_Ring_toAddGroupWithOne___redArg(lean_object*);
static lean_object* l_Tower_Cohom_b___closed__0;
static lean_object* l_Tower_Cohom_b___closed__1;
lean_object* l_Multiplicative_ofAdd(lean_object*);
lean_object* l_Tower_Cohom_line___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Cohom_b(lean_object*);
lean_object* l_ZMod_instField___redArg(lean_object*);
static lean_object* _init_l_Tower_Cohom_b___closed__0() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = lean_unsigned_to_nat(2u);
x_2 = l_ZMod_instField___redArg(x_1);
return x_2;
}
}
static lean_object* _init_l_Tower_Cohom_b___closed__1() {
_start:
{
lean_object* x_1; lean_object* x_2; 
x_1 = l_Tower_Cohom_b___closed__0;
x_2 = l_Field_toDivisionRing___redArg(x_1);
return x_2;
}
}
static lean_object* _init_l_Tower_Cohom_b___closed__2() {
_start:
{
lean_object* x_1; 
x_1 = l_Multiplicative_ofAdd(lean_box(0));
return x_1;
}
}
LEAN_EXPORT lean_object* l_Tower_Cohom_b(lean_object* x_1) {
_start:
{
lean_object* x_2; lean_object* x_3; lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; 
x_2 = l_Tower_Cohom_b___closed__1;
x_3 = lean_ctor_get(x_2, 0);
lean_inc_ref(x_3);
x_4 = l_Ring_toAddGroupWithOne___redArg(x_3);
x_5 = lean_ctor_get(x_4, 1);
lean_inc_ref(x_5);
lean_dec_ref(x_4);
x_6 = lean_ctor_get(x_5, 2);
lean_inc(x_6);
lean_dec_ref(x_5);
x_7 = l_Tower_Cohom_b___closed__2;
x_8 = lean_ctor_get(x_7, 0);
lean_inc(x_8);
x_9 = l_Tower_Cohom_line___redArg(x_6);
x_10 = lean_apply_1(x_8, x_9);
return x_10;
}
}
lean_object* initialize_Init(uint8_t builtin, lean_object*);
lean_object* initialize_Tower_Cohom(uint8_t builtin, lean_object*);
lean_object* initialize_Tower_Graph(uint8_t builtin, lean_object*);
lean_object* initialize_Tower_Shears(uint8_t builtin, lean_object*);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Tower_CohomBridge(uint8_t builtin, lean_object* w) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Tower_Cohom(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Tower_Graph(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Tower_Shears(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Tower_Cohom_b___closed__0 = _init_l_Tower_Cohom_b___closed__0();
lean_mark_persistent(l_Tower_Cohom_b___closed__0);
l_Tower_Cohom_b___closed__1 = _init_l_Tower_Cohom_b___closed__1();
lean_mark_persistent(l_Tower_Cohom_b___closed__1);
l_Tower_Cohom_b___closed__2 = _init_l_Tower_Cohom_b___closed__2();
lean_mark_persistent(l_Tower_Cohom_b___closed__2);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
