// Lean compiler output
// Module: Tower.StartBlock
// Imports: Init Tower.Start Tower.Recurrence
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
LEAN_EXPORT lean_object* l_Tower_Start_generalLinear;
static lean_object* l_Tower_Start_generalLinear___closed__0;
lean_object* l_Tower_Start_linearLift(lean_object*);
static lean_object* _init_l_Tower_Start_generalLinear___closed__0() {
_start:
{
lean_object* x_1; 
x_1 = lean_alloc_closure((void*)(l_Tower_Start_linearLift), 1, 0);
return x_1;
}
}
static lean_object* _init_l_Tower_Start_generalLinear() {
_start:
{
lean_object* x_1; 
x_1 = l_Tower_Start_generalLinear___closed__0;
return x_1;
}
}
lean_object* initialize_Init(uint8_t builtin, lean_object*);
lean_object* initialize_Tower_Start(uint8_t builtin, lean_object*);
lean_object* initialize_Tower_Recurrence(uint8_t builtin, lean_object*);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Tower_StartBlock(uint8_t builtin, lean_object* w) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Tower_Start(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Tower_Recurrence(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Tower_Start_generalLinear___closed__0 = _init_l_Tower_Start_generalLinear___closed__0();
lean_mark_persistent(l_Tower_Start_generalLinear___closed__0);
l_Tower_Start_generalLinear = _init_l_Tower_Start_generalLinear();
lean_mark_persistent(l_Tower_Start_generalLinear);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
