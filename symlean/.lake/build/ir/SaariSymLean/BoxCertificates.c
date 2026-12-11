// Lean compiler output
// Module: SaariSymLean.BoxCertificates
// Imports: public import Init public meta import Init public import CAS public import CAS.Cert.Shard public import FloatLib.Tactic.Interval public meta import CAS.CEGA public meta import CAS.Cert.Shard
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
lean_object* lean_nat_mul(lean_object*, lean_object*);
lean_object* lean_nat_add(lean_object*, lean_object*);
lean_object* lp_SymLean_CAS_Cert_gridBall(lean_object*, lean_object*, lean_object*, lean_object*, lean_object*);
uint8_t lp_SymLean_CAS_Cert_Cond_run___redArg(lean_object*, lean_object*, lean_object*);
LEAN_EXPORT lean_object* lp_SaariSymLean_SaariSymLean_BoxCertificates_dyadicMeshBall(lean_object*);
LEAN_EXPORT lean_object* lp_SaariSymLean_SaariSymLean_BoxCertificates_dyadicMeshBall___boxed(lean_object*);
static const lean_ctor_object lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 1}, .m_objs = {((lean_object*)(((size_t)(0) << 1) | 1))}};
static const lean_object* lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__0 = (const lean_object*)&lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__0_value;
static const lean_ctor_object lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__1_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 5}, .m_objs = {((lean_object*)&lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__0_value)}};
static const lean_object* lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__1 = (const lean_object*)&lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__1_value;
static const lean_ctor_object lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__2_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1) << 1) | 1))}};
static const lean_object* lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__2 = (const lean_object*)&lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__2_value;
static const lean_ctor_object lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__3_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 8}, .m_objs = {((lean_object*)&lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__1_value),((lean_object*)&lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__2_value)}};
static const lean_object* lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__3 = (const lean_object*)&lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__3_value;
static const lean_ctor_object lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__4_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(5) << 1) | 1))}};
static const lean_object* lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__4 = (const lean_object*)&lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__4_value;
static const lean_ctor_object lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__5_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(34256) << 1) | 1))}};
static const lean_object* lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__5 = (const lean_object*)&lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__5_value;
static const lean_ctor_object lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__6_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 11}, .m_objs = {((lean_object*)&lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__3_value),((lean_object*)(((size_t)(3) << 1) | 1))}};
static const lean_object* lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__6 = (const lean_object*)&lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__6_value;
static const lean_ctor_object lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__7_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 7}, .m_objs = {((lean_object*)&lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__5_value),((lean_object*)&lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__6_value)}};
static const lean_object* lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__7 = (const lean_object*)&lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__7_value;
static const lean_ctor_object lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__8_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(10140) << 1) | 1))}};
static const lean_object* lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__8 = (const lean_object*)&lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__8_value;
static const lean_ctor_object lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__9_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 11}, .m_objs = {((lean_object*)&lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__3_value),((lean_object*)(((size_t)(2) << 1) | 1))}};
static const lean_object* lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__9 = (const lean_object*)&lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__9_value;
static const lean_ctor_object lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__10_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 7}, .m_objs = {((lean_object*)&lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__8_value),((lean_object*)&lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__9_value)}};
static const lean_object* lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__10 = (const lean_object*)&lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__10_value;
static const lean_ctor_object lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__11_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 6}, .m_objs = {((lean_object*)&lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__7_value),((lean_object*)&lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__10_value)}};
static const lean_object* lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__11 = (const lean_object*)&lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__11_value;
static const lean_ctor_object lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__12_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*1 + 0, .m_other = 1, .m_tag = 0}, .m_objs = {((lean_object*)(((size_t)(1437) << 1) | 1))}};
static const lean_object* lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__12 = (const lean_object*)&lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__12_value;
static const lean_ctor_object lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__13_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 7}, .m_objs = {((lean_object*)&lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__12_value),((lean_object*)&lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__3_value)}};
static const lean_object* lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__13 = (const lean_object*)&lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__13_value;
static const lean_ctor_object lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__14_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 6}, .m_objs = {((lean_object*)&lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__11_value),((lean_object*)&lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__13_value)}};
static const lean_object* lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__14 = (const lean_object*)&lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__14_value;
static const lean_ctor_object lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__15_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_ctor_object) + sizeof(void*)*2 + 0, .m_other = 2, .m_tag = 0}, .m_objs = {((lean_object*)&lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__4_value),((lean_object*)&lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__14_value)}};
static const lean_object* lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__15 = (const lean_object*)&lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__15_value;
LEAN_EXPORT lean_object* lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond(lean_object*);
static const lean_closure_object lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellTest___closed__0_value = {.m_header = {.m_rc = 0, .m_cs_sz = sizeof(lean_closure_object) + sizeof(void*)*0, .m_other = 0, .m_tag = 245}, .m_fun = (void*)lp_SaariSymLean_SaariSymLean_BoxCertificates_dyadicMeshBall___boxed, .m_arity = 1, .m_num_fixed = 0, .m_objs = {} };
static const lean_object* lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellTest___closed__0 = (const lean_object*)&lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellTest___closed__0_value;
LEAN_EXPORT uint8_t lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellTest(lean_object*);
LEAN_EXPORT lean_object* lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellTest___boxed(lean_object*);
LEAN_EXPORT lean_object* lp_SaariSymLean_SaariSymLean_BoxCertificates_dyadicMeshBall(lean_object* v_k_1_){
_start:
{
lean_object* v___x_2_; lean_object* v___x_3_; lean_object* v___x_4_; lean_object* v___x_5_; lean_object* v___x_6_; lean_object* v___x_7_; lean_object* v___x_8_; lean_object* v___x_9_; 
v___x_2_ = lean_unsigned_to_nat(96u);
v___x_3_ = lean_unsigned_to_nat(8u);
v___x_4_ = lean_unsigned_to_nat(257u);
v___x_5_ = lean_unsigned_to_nat(16u);
v___x_6_ = lean_nat_mul(v___x_5_, v_k_1_);
v___x_7_ = lean_nat_add(v___x_4_, v___x_6_);
lean_dec(v___x_6_);
v___x_8_ = lean_unsigned_to_nat(0u);
v___x_9_ = lp_SymLean_CAS_Cert_gridBall(v___x_2_, v___x_3_, v___x_7_, v___x_8_, v___x_8_);
lean_dec(v___x_7_);
return v___x_9_;
}
}
LEAN_EXPORT lean_object* lp_SaariSymLean_SaariSymLean_BoxCertificates_dyadicMeshBall___boxed(lean_object* v_k_10_){
_start:
{
lean_object* v_res_11_; 
v_res_11_ = lp_SaariSymLean_SaariSymLean_BoxCertificates_dyadicMeshBall(v_k_10_);
lean_dec(v_k_10_);
return v_res_11_;
}
}
LEAN_EXPORT lean_object* lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond(lean_object* v_k_53_){
_start:
{
lean_object* v___x_54_; lean_object* v___x_55_; lean_object* v___x_56_; lean_object* v___x_57_; lean_object* v___x_58_; lean_object* v___x_59_; lean_object* v___x_60_; lean_object* v___x_61_; lean_object* v___x_62_; 
v___x_54_ = lean_unsigned_to_nat(1u);
lean_inc(v_k_53_);
v___x_55_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_55_, 0, v_k_53_);
v___x_56_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_56_, 0, v___x_55_);
v___x_57_ = lean_nat_add(v_k_53_, v___x_54_);
lean_dec(v_k_53_);
v___x_58_ = lean_alloc_ctor(0, 1, 0);
lean_ctor_set(v___x_58_, 0, v___x_57_);
v___x_59_ = lean_alloc_ctor(5, 1, 0);
lean_ctor_set(v___x_59_, 0, v___x_58_);
v___x_60_ = lean_unsigned_to_nat(3u);
v___x_61_ = ((lean_object*)(lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond___closed__15));
v___x_62_ = lean_alloc_ctor(6, 4, 0);
lean_ctor_set(v___x_62_, 0, v___x_56_);
lean_ctor_set(v___x_62_, 1, v___x_59_);
lean_ctor_set(v___x_62_, 2, v___x_60_);
lean_ctor_set(v___x_62_, 3, v___x_61_);
return v___x_62_;
}
}
LEAN_EXPORT uint8_t lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellTest(lean_object* v_k_64_){
_start:
{
lean_object* v___x_65_; lean_object* v___x_66_; lean_object* v___x_67_; uint8_t v___x_68_; 
v___x_65_ = lean_unsigned_to_nat(96u);
v___x_66_ = ((lean_object*)(lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellTest___closed__0));
v___x_67_ = lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellCond(v_k_64_);
v___x_68_ = lp_SymLean_CAS_Cert_Cond_run___redArg(v___x_65_, v___x_66_, v___x_67_);
return v___x_68_;
}
}
LEAN_EXPORT lean_object* lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellTest___boxed(lean_object* v_k_69_){
_start:
{
uint8_t v_res_70_; lean_object* v_r_71_; 
v_res_70_ = lp_SaariSymLean_SaariSymLean_BoxCertificates_saariGammaCellTest(v_k_69_);
v_r_71_ = lean_box(v_res_70_);
return v_r_71_;
}
}
lean_object* runtime_initialize_Init(uint8_t builtin);
lean_object* runtime_initialize_SymLean_CAS(uint8_t builtin);
lean_object* runtime_initialize_SymLean_CAS_Cert_Shard(uint8_t builtin);
lean_object* runtime_initialize_floatlib_FloatLib_Tactic_Interval(uint8_t builtin);
void lean_initialize();
static bool _G_runtime_initialized = false;
LEAN_EXPORT lean_object* runtime_initialize_SaariSymLean_SaariSymLean_BoxCertificates(uint8_t builtin) {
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
res = runtime_initialize_SymLean_CAS_Cert_Shard(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_floatlib_FloatLib_Tactic_Interval(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* runtime_initialize_Init(uint8_t builtin);
lean_object* runtime_initialize_SymLean_CAS_CEGA(uint8_t builtin);
lean_object* runtime_initialize_SymLean_CAS_Cert_Shard(uint8_t builtin);
static bool _G_meta_initialized = false;
LEAN_EXPORT lean_object* meta_initialize_SaariSymLean_SaariSymLean_BoxCertificates(uint8_t builtin) {
lean_object * res;
if (_G_meta_initialized) return lean_io_result_mk_ok(lean_box(0));
_G_meta_initialized = true;
res = runtime_initialize_Init(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_SymLean_CAS_CEGA(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_SymLean_CAS_Cert_Shard(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return lean_io_result_mk_ok(lean_box(0));
}
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_Init(uint8_t builtin);
lean_object* initialize_SymLean_CAS(uint8_t builtin);
lean_object* initialize_SymLean_CAS_Cert_Shard(uint8_t builtin);
lean_object* initialize_floatlib_FloatLib_Tactic_Interval(uint8_t builtin);
lean_object* initialize_SymLean_CAS_CEGA(uint8_t builtin);
lean_object* initialize_SymLean_CAS_Cert_Shard(uint8_t builtin);
static bool _G_initialized = false;
LEAN_EXPORT lean_object* initialize_SaariSymLean_SaariSymLean_BoxCertificates(uint8_t builtin) {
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
res = initialize_SymLean_CAS_Cert_Shard(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_floatlib_FloatLib_Tactic_Interval(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_SymLean_CAS_CEGA(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = initialize_SymLean_CAS_Cert_Shard(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = runtime_initialize_SaariSymLean_SaariSymLean_BoxCertificates(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
res = meta_initialize_SaariSymLean_SaariSymLean_BoxCertificates(builtin);
if (lean_io_result_is_error(res)) return res;
lean_dec_ref(res);
return initialize_SaariSymLean_SaariSymLean_BoxCertificates(builtin);
}
#ifdef __cplusplus
}
#endif
