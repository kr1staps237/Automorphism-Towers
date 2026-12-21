// Lean compiler output
// Module: Tower.Recover
// Imports: Init Tower.Marked Tower.Stabilizer Tower.Normalize Tower.Equipped Tower.CoordinateChange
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
LEAN_EXPORT lean_object* l_Tower_Recover_ofPair___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Recover_system(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Tower_Equipped_System_pair___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Recover_toL___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Recover_toL(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Recover_system___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Recover_ofPair___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Recover_fromForm___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* l_Tower_Recover_system___redArg___closed__4;
LEAN_EXPORT lean_object* l_Tower_Recover_toL___redArg___lam__0(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Recover_system___redArg(lean_object*, lean_object*);
static lean_object* l_Tower_Recover_system___redArg___closed__3;
static lean_object* l_Tower_Recover_system___redArg___closed__1;
LEAN_EXPORT lean_object* l_Tower_Recover_form___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Recover_ofPair(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Recover_inner___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Recover_toL___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
static lean_object* l_Tower_Recover_inner___redArg___lam__0___closed__0;
static lean_object* l_Tower_Recover_system___redArg___closed__0;
LEAN_EXPORT lean_object* l_Tower_Recover_fromForm(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Recover_inner___redArg___lam__0(lean_object*, lean_object*, lean_object*);
lean_object* l_MulAut_conj___redArg(lean_object*);
lean_object* l_Tower_Equipped_System_realize___redArg(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Recover_inner___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Recover_inner___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Recover_form___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_MonoidHom_comp___redArg(lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Recover_toL___redArg___lam__0___boxed(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_SubgroupClass_subtype___lam__0___boxed(lean_object*);
static lean_object* l_Tower_Recover_system___redArg___closed__2;
lean_object* l_Equiv_refl(lean_object*);
lean_object* l_MulHom_fst___lam__0___boxed(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Recover_fromForm___redArg(lean_object*);
LEAN_EXPORT lean_object* l_Tower_Recover_form(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* l_Tower_Recover_inner(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
lean_object* l_Tower_Natural_natural___redArg(lean_object*);
lean_object* l_MulHom_snd___lam__0___boxed(lean_object*);
static lean_object* _init_l_Tower_Recover_inner___redArg___lam__0___closed__0() {
_start:
{
lean_object* x_1; 
x_1 = l_Equiv_refl(lean_box(0));
return x_1;
}
}
LEAN_EXPORT lean_object* l_Tower_Recover_inner___redArg___lam__0(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; 
x_4 = l_Tower_Recover_inner___redArg___lam__0___closed__0;
x_5 = lean_apply_1(x_1, x_3);
x_6 = l_MulAut_conj___redArg(x_2);
x_7 = lean_apply_1(x_6, x_5);
x_8 = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(x_8, 0, x_4);
lean_ctor_set(x_8, 1, x_7);
return x_8;
}
}
LEAN_EXPORT lean_object* l_Tower_Recover_inner___redArg(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; lean_object* x_4; 
x_3 = lean_ctor_get(x_2, 1);
lean_inc(x_3);
lean_dec_ref(x_2);
x_4 = lean_alloc_closure((void*)(l_Tower_Recover_inner___redArg___lam__0___boxed), 3, 2);
lean_closure_set(x_4, 0, x_3);
lean_closure_set(x_4, 1, x_1);
return x_4;
}
}
LEAN_EXPORT lean_object* l_Tower_Recover_inner(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5) {
_start:
{
lean_object* x_6; 
x_6 = l_Tower_Recover_inner___redArg(x_3, x_5);
return x_6;
}
}
LEAN_EXPORT lean_object* l_Tower_Recover_inner___redArg___lam__0___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; 
x_4 = l_Tower_Recover_inner___redArg___lam__0(x_1, x_2, x_3);
lean_dec_ref(x_2);
return x_4;
}
}
LEAN_EXPORT lean_object* l_Tower_Recover_inner___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5) {
_start:
{
lean_object* x_6; 
x_6 = l_Tower_Recover_inner(x_1, x_2, x_3, x_4, x_5);
lean_dec_ref(x_4);
return x_6;
}
}
static lean_object* _init_l_Tower_Recover_system___redArg___closed__0() {
_start:
{
lean_object* x_1; 
x_1 = lean_alloc_closure((void*)(l_MulHom_snd___lam__0___boxed), 1, 0);
return x_1;
}
}
static lean_object* _init_l_Tower_Recover_system___redArg___closed__1() {
_start:
{
lean_object* x_1; 
x_1 = lean_alloc_closure((void*)(l_SubgroupClass_subtype___lam__0___boxed), 1, 0);
return x_1;
}
}
static lean_object* _init_l_Tower_Recover_system___redArg___closed__2() {
_start:
{
lean_object* x_1; lean_object* x_2; lean_object* x_3; 
x_1 = l_Tower_Recover_system___redArg___closed__1;
x_2 = l_Tower_Recover_system___redArg___closed__0;
x_3 = l_MonoidHom_comp___redArg(x_2, x_1);
return x_3;
}
}
static lean_object* _init_l_Tower_Recover_system___redArg___closed__3() {
_start:
{
lean_object* x_1; 
x_1 = lean_alloc_closure((void*)(l_MulHom_fst___lam__0___boxed), 1, 0);
return x_1;
}
}
static lean_object* _init_l_Tower_Recover_system___redArg___closed__4() {
_start:
{
lean_object* x_1; lean_object* x_2; lean_object* x_3; 
x_1 = l_Tower_Recover_system___redArg___closed__1;
x_2 = l_Tower_Recover_system___redArg___closed__3;
x_3 = l_MonoidHom_comp___redArg(x_2, x_1);
return x_3;
}
}
LEAN_EXPORT lean_object* l_Tower_Recover_system___redArg(lean_object* x_1, lean_object* x_2) {
_start:
{
lean_object* x_3; lean_object* x_4; lean_object* x_5; lean_object* x_6; 
x_3 = l_Tower_Recover_system___redArg___closed__2;
x_4 = l_Tower_Recover_system___redArg___closed__4;
x_5 = l_Tower_Recover_inner___redArg(x_1, x_2);
x_6 = lean_alloc_ctor(0, 3, 0);
lean_ctor_set(x_6, 0, x_3);
lean_ctor_set(x_6, 1, x_4);
lean_ctor_set(x_6, 2, x_5);
return x_6;
}
}
LEAN_EXPORT lean_object* l_Tower_Recover_system(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6) {
_start:
{
lean_object* x_7; 
x_7 = l_Tower_Recover_system___redArg(x_3, x_5);
return x_7;
}
}
LEAN_EXPORT lean_object* l_Tower_Recover_system___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6) {
_start:
{
lean_object* x_7; 
x_7 = l_Tower_Recover_system(x_1, x_2, x_3, x_4, x_5, x_6);
lean_dec_ref(x_4);
return x_7;
}
}
LEAN_EXPORT lean_object* l_Tower_Recover_ofPair___redArg(lean_object* x_1) {
_start:
{
uint8_t x_2; 
x_2 = !lean_is_exclusive(x_1);
if (x_2 == 0)
{
lean_object* x_3; lean_object* x_4; 
x_3 = lean_ctor_get(x_1, 0);
x_4 = lean_ctor_get(x_1, 1);
lean_ctor_set(x_1, 1, x_3);
lean_ctor_set(x_1, 0, x_4);
return x_1;
}
else
{
lean_object* x_5; lean_object* x_6; lean_object* x_7; 
x_5 = lean_ctor_get(x_1, 0);
x_6 = lean_ctor_get(x_1, 1);
lean_inc(x_6);
lean_inc(x_5);
lean_dec(x_1);
x_7 = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(x_7, 0, x_6);
lean_ctor_set(x_7, 1, x_5);
return x_7;
}
}
}
LEAN_EXPORT lean_object* l_Tower_Recover_ofPair(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6) {
_start:
{
lean_object* x_7; 
x_7 = l_Tower_Recover_ofPair___redArg(x_6);
return x_7;
}
}
LEAN_EXPORT lean_object* l_Tower_Recover_ofPair___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6) {
_start:
{
lean_object* x_7; 
x_7 = l_Tower_Recover_ofPair(x_1, x_2, x_3, x_4, x_5, x_6);
lean_dec_ref(x_5);
lean_dec_ref(x_4);
lean_dec_ref(x_3);
return x_7;
}
}
LEAN_EXPORT lean_object* l_Tower_Recover_form___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3) {
_start:
{
lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; 
x_4 = lean_ctor_get(x_3, 0);
lean_inc(x_4);
x_5 = lean_ctor_get(x_3, 1);
lean_inc(x_5);
lean_dec_ref(x_3);
x_6 = lean_ctor_get(x_4, 0);
lean_inc(x_6);
x_7 = lean_ctor_get(x_4, 1);
lean_inc(x_7);
lean_dec(x_4);
x_8 = lean_ctor_get(x_5, 0);
lean_inc(x_8);
x_9 = lean_ctor_get(x_5, 1);
lean_inc(x_9);
lean_dec(x_5);
x_10 = l_Tower_Recover_system___redArg(x_1, x_2);
x_11 = l_Tower_Equipped_System_pair___redArg(x_10, x_7);
x_12 = lean_alloc_ctor(0, 4, 0);
lean_ctor_set(x_12, 0, x_6);
lean_ctor_set(x_12, 1, x_8);
lean_ctor_set(x_12, 2, x_9);
lean_ctor_set(x_12, 3, x_11);
return x_12;
}
}
LEAN_EXPORT lean_object* l_Tower_Recover_form(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6, lean_object* x_7, lean_object* x_8, lean_object* x_9, lean_object* x_10) {
_start:
{
lean_object* x_11; 
x_11 = l_Tower_Recover_form___redArg(x_4, x_6, x_10);
return x_11;
}
}
LEAN_EXPORT lean_object* l_Tower_Recover_form___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6, lean_object* x_7, lean_object* x_8, lean_object* x_9, lean_object* x_10) {
_start:
{
lean_object* x_11; 
x_11 = l_Tower_Recover_form(x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9, x_10);
lean_dec_ref(x_9);
lean_dec(x_8);
lean_dec_ref(x_5);
return x_11;
}
}
LEAN_EXPORT lean_object* l_Tower_Recover_fromForm___redArg(lean_object* x_1) {
_start:
{
lean_object* x_2; lean_object* x_3; lean_object* x_4; lean_object* x_5; lean_object* x_6; lean_object* x_7; lean_object* x_8; lean_object* x_9; 
x_2 = lean_ctor_get(x_1, 0);
lean_inc(x_2);
x_3 = lean_ctor_get(x_1, 1);
lean_inc_ref(x_3);
x_4 = lean_ctor_get(x_1, 2);
lean_inc_ref(x_4);
x_5 = lean_ctor_get(x_1, 3);
lean_inc_ref(x_5);
lean_dec_ref(x_1);
x_6 = l_Tower_Recover_ofPair___redArg(x_5);
x_7 = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(x_7, 0, x_2);
lean_ctor_set(x_7, 1, x_6);
x_8 = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(x_8, 0, x_3);
lean_ctor_set(x_8, 1, x_4);
x_9 = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(x_9, 0, x_7);
lean_ctor_set(x_9, 1, x_8);
return x_9;
}
}
LEAN_EXPORT lean_object* l_Tower_Recover_fromForm(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6, lean_object* x_7, lean_object* x_8, lean_object* x_9, lean_object* x_10) {
_start:
{
lean_object* x_11; 
x_11 = l_Tower_Recover_fromForm___redArg(x_10);
return x_11;
}
}
LEAN_EXPORT lean_object* l_Tower_Recover_fromForm___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6, lean_object* x_7, lean_object* x_8, lean_object* x_9, lean_object* x_10) {
_start:
{
lean_object* x_11; 
x_11 = l_Tower_Recover_fromForm(x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9, x_10);
lean_dec_ref(x_9);
lean_dec(x_8);
lean_dec_ref(x_6);
lean_dec_ref(x_5);
lean_dec_ref(x_4);
return x_11;
}
}
LEAN_EXPORT lean_object* l_Tower_Recover_toL___redArg___lam__0(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6, lean_object* x_7) {
_start:
{
lean_object* x_8; lean_object* x_9; lean_object* x_10; lean_object* x_11; lean_object* x_12; lean_object* x_13; 
x_8 = lean_ctor_get(x_7, 1);
lean_inc(x_1);
x_9 = l_Tower_Natural_natural___redArg(x_1);
lean_inc(x_8);
x_10 = lean_apply_1(x_9, x_8);
x_11 = l_Tower_Equipped_System_realize___redArg(x_2, x_3, x_4, x_5, x_1, x_6);
x_12 = lean_apply_1(x_11, x_7);
x_13 = lean_alloc_ctor(0, 2, 0);
lean_ctor_set(x_13, 0, x_10);
lean_ctor_set(x_13, 1, x_12);
return x_13;
}
}
LEAN_EXPORT lean_object* l_Tower_Recover_toL___redArg(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5) {
_start:
{
lean_object* x_6; lean_object* x_7; 
lean_inc_ref(x_3);
lean_inc_ref(x_1);
x_6 = l_Tower_Recover_system___redArg(x_1, x_3);
x_7 = lean_alloc_closure((void*)(l_Tower_Recover_toL___redArg___lam__0___boxed), 7, 6);
lean_closure_set(x_7, 0, x_4);
lean_closure_set(x_7, 1, x_1);
lean_closure_set(x_7, 2, x_2);
lean_closure_set(x_7, 3, x_3);
lean_closure_set(x_7, 4, x_6);
lean_closure_set(x_7, 5, x_5);
return x_7;
}
}
LEAN_EXPORT lean_object* l_Tower_Recover_toL(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6, lean_object* x_7, lean_object* x_8, lean_object* x_9, lean_object* x_10, lean_object* x_11) {
_start:
{
lean_object* x_12; 
x_12 = l_Tower_Recover_toL___redArg(x_4, x_5, x_6, x_9, x_10);
return x_12;
}
}
LEAN_EXPORT lean_object* l_Tower_Recover_toL___redArg___lam__0___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6, lean_object* x_7) {
_start:
{
lean_object* x_8; 
x_8 = l_Tower_Recover_toL___redArg___lam__0(x_1, x_2, x_3, x_4, x_5, x_6, x_7);
lean_dec_ref(x_2);
return x_8;
}
}
LEAN_EXPORT lean_object* l_Tower_Recover_toL___boxed(lean_object* x_1, lean_object* x_2, lean_object* x_3, lean_object* x_4, lean_object* x_5, lean_object* x_6, lean_object* x_7, lean_object* x_8, lean_object* x_9, lean_object* x_10, lean_object* x_11) {
_start:
{
lean_object* x_12; 
x_12 = l_Tower_Recover_toL(x_1, x_2, x_3, x_4, x_5, x_6, x_7, x_8, x_9, x_10, x_11);
lean_dec(x_7);
return x_12;
}
}
lean_object* initialize_Init(uint8_t builtin, lean_object*);
lean_object* initialize_Tower_Marked(uint8_t builtin, lean_object*);
lean_object* initialize_Tower_Stabilizer(uint8_t builtin, lean_object*);
lean_object* initialize_Tower_Normalize(uint8_t builtin, lean_object*);
lean_object* initialize_Tower_Equipped(uint8_t builtin, lean_object*);
lean_object* initialize_Tower_CoordinateChange(uint8_t builtin, lean_object*);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_Tower_Recover(uint8_t builtin, lean_object* w) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Tower_Marked(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Tower_Stabilizer(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Tower_Normalize(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Tower_Equipped(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Tower_CoordinateChange(builtin, lean_io_mk_world());
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
l_Tower_Recover_inner___redArg___lam__0___closed__0 = _init_l_Tower_Recover_inner___redArg___lam__0___closed__0();
lean_mark_persistent(l_Tower_Recover_inner___redArg___lam__0___closed__0);
l_Tower_Recover_system___redArg___closed__0 = _init_l_Tower_Recover_system___redArg___closed__0();
lean_mark_persistent(l_Tower_Recover_system___redArg___closed__0);
l_Tower_Recover_system___redArg___closed__1 = _init_l_Tower_Recover_system___redArg___closed__1();
lean_mark_persistent(l_Tower_Recover_system___redArg___closed__1);
l_Tower_Recover_system___redArg___closed__2 = _init_l_Tower_Recover_system___redArg___closed__2();
lean_mark_persistent(l_Tower_Recover_system___redArg___closed__2);
l_Tower_Recover_system___redArg___closed__3 = _init_l_Tower_Recover_system___redArg___closed__3();
lean_mark_persistent(l_Tower_Recover_system___redArg___closed__3);
l_Tower_Recover_system___redArg___closed__4 = _init_l_Tower_Recover_system___redArg___closed__4();
lean_mark_persistent(l_Tower_Recover_system___redArg___closed__4);
return lean_io_result_mk_ok(lean_box(0));
}
#ifdef __cplusplus
}
#endif
