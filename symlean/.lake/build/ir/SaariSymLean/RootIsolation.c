// Lean compiler output
// Module: SaariSymLean.RootIsolation
// Imports: public import Init public meta import Init public import CAS public meta import CAS.CEGA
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
LEAN_EXPORT lean_object* lp_SaariSymLean___private_SaariSymLean_RootIsolation_0__CAS_Polynomial_RealRoot_RootLoc_Holds_match__1_splitter___redArg(lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_SaariSymLean___private_SaariSymLean_RootIsolation_0__CAS_Polynomial_RealRoot_RootLoc_Holds_match__1_splitter(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_SaariSymLean___private_SaariSymLean_RootIsolation_0__CAS_Polynomial_RealRoot_RootLoc_Holds_match__1_splitter___redArg(lean_object* v_x_1_, lean_object* v_x_2_, lean_object* v_h__1_3_, lean_object* v_h__2_4_){
_start:
{
if (lean_obj_tag(v_x_1_) == 0)
{
lean_object* v_lo_5_; lean_object* v_hi_6_; lean_object* v___x_7_; 
lean_dec(v_h__2_4_);
v_lo_5_ = lean_ctor_get(v_x_1_, 0);
lean_inc_ref(v_lo_5_);
v_hi_6_ = lean_ctor_get(v_x_1_, 1);
lean_inc_ref(v_hi_6_);
lean_dec_ref_known(v_x_1_, 2);
v___x_7_ = lean_apply_3(v_h__1_3_, v_lo_5_, v_hi_6_, v_x_2_);
return v___x_7_;
}
else
{
lean_object* v_q_8_; lean_object* v___x_9_; 
lean_dec(v_h__1_3_);
v_q_8_ = lean_ctor_get(v_x_1_, 0);
lean_inc_ref(v_q_8_);
lean_dec_ref_known(v_x_1_, 1);
v___x_9_ = lean_apply_2(v_h__2_4_, v_q_8_, v_x_2_);
return v___x_9_;
}
}
}
LEAN_EXPORT lean_object* lp_SaariSymLean___private_SaariSymLean_RootIsolation_0__CAS_Polynomial_RealRoot_RootLoc_Holds_match__1_splitter(lean_object* v_motive_10_, lean_object* v_x_11_, lean_object* v_x_12_, lean_object* v_h__1_13_, lean_object* v_h__2_14_){
_start:
{
if (lean_obj_tag(v_x_11_) == 0)
{
lean_object* v_lo_15_; lean_object* v_hi_16_; lean_object* v___x_17_; 
lean_dec(v_h__2_14_);
v_lo_15_ = lean_ctor_get(v_x_11_, 0);
lean_inc_ref(v_lo_15_);
v_hi_16_ = lean_ctor_get(v_x_11_, 1);
lean_inc_ref(v_hi_16_);
lean_dec_ref_known(v_x_11_, 2);
v___x_17_ = lean_apply_3(v_h__1_13_, v_lo_15_, v_hi_16_, v_x_12_);
return v___x_17_;
}
else
{
lean_object* v_q_18_; lean_object* v___x_19_; 
lean_dec(v_h__1_13_);
v_q_18_ = lean_ctor_get(v_x_11_, 0);
lean_inc_ref(v_q_18_);
lean_dec_ref_known(v_x_11_, 1);
v___x_19_ = lean_apply_2(v_h__2_14_, v_q_18_, v_x_12_);
return v___x_19_;
}
}
}
lean_object* runtime_initialize_Init(uint8_t builtin);
lean_object* runtime_initialize_SymLean_CAS(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_SaariSymLean_SaariSymLean_RootIsolation(uint8_t builtin) {
lean_object * res;
if (_G_runtime_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_runtime_initialized = true;
lean_initialize();
res = runtime_initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_SymLean_CAS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Init(uint8_t builtin);
lean_object* runtime_initialize_SymLean_CAS_CEGA(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_SaariSymLean_SaariSymLean_RootIsolation(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_SymLean_CAS_CEGA(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_SymLean_CAS(uint8_t builtin);
lean_object* initialize_SymLean_CAS_CEGA(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_SaariSymLean_SaariSymLean_RootIsolation(uint8_t builtin) {
lean_object * res;
if (_G_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_initialized = true;
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_SymLean_CAS(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_SymLean_CAS_CEGA(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_SaariSymLean_SaariSymLean_RootIsolation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_SaariSymLean_SaariSymLean_RootIsolation(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_SaariSymLean_SaariSymLean_RootIsolation(builtin);
}
#ifdef __cplusplus
}
#endif
