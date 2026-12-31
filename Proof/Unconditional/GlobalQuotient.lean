module

public import Unconditional.GlobalLong

@[expose] public section


/-! Quotients of a discrete representation by the image of a coefficient map. -/
noncomputable section
namespace GlobalProof.FF.GlobalLong
open NewProof NewProof.Selmer
set_option maxHeartbeats 900000
set_option maxRecDepth 11000
set_option synthInstance.maxHeartbeats 120000
set_option Elab.async false

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]
  {A B : Action R G} (i : A.Hom B)

def quotLinear (g : G) : (B.M ⧸ i.map.range) →ₗ[R] (B.M ⧸ i.map.range) :=
  i.map.range.mapQ i.map.range (B.act g).toLinearMap (by
    rintro _ ⟨x,rfl⟩
    exact ⟨_,i.equiv g x⟩)

theorem quot_on_mk (g : G) (x : B.M) :
    quotLinear i g (i.map.range.mkQ x) = i.map.range.mkQ (B.act g x) := rfl

theorem quot_id (x : B.M ⧸ i.map.range) : quotLinear i 1 x = x := by
  obtain ⟨a,rfl⟩ := i.map.range.mkQ_surjective x
  rw [quot_on_mk,map_one]
  rfl

theorem quot_mul (g h : G) (x : B.M ⧸ i.map.range) :
    quotLinear i (g*h) x = quotLinear i g (quotLinear i h x) := by
  obtain ⟨a,rfl⟩ := i.map.range.mkQ_surjective x
  rw [quot_on_mk,quot_on_mk,quot_on_mk,map_mul]
  rfl

def quotAct (g : G) : (B.M ⧸ i.map.range) ≃ₗ[R] (B.M ⧸ i.map.range) where
  __ := quotLinear i g
  invFun := quotLinear i g⁻¹
  left_inv x := by
    change quotLinear i g⁻¹ (quotLinear i g x) = x
    rw [← quot_mul,inv_mul_cancel,quot_id]
  right_inv x := by
    change quotLinear i g (quotLinear i g⁻¹ x) = x
    rw [← quot_mul,mul_inv_cancel,quot_id]

def cok : Action R G where
  M := ModuleCat.of R (B.M ⧸ i.map.range)
  act := {
    toFun := quotAct i
    map_one' := LinearEquiv.ext (quot_id i)
    map_mul' g h := LinearEquiv.ext (quot_mul i g h) }
  lc x := by
    obtain ⟨a,rfl⟩ := i.map.range.mkQ_surjective x
    exact (B.lc a).comp i.map.range.mkQ

def proj : B.Hom (cok i) where
  map := i.map.range.mkQ
  equiv _ _ := rfl

theorem quotientExact (hi : Function.Injective i.map) : Action.Exact i (proj i) :=
  ⟨hi,i.map.range.mkQ_surjective,fun _ => Submodule.Quotient.mk_eq_zero _⟩

theorem quotientFinite [Finite B.M] : Finite (cok i).M :=
  Finite.of_surjective (proj i).map i.map.range.mkQ_surjective

theorem kill_cok (n : ℕ) (hk : ∀ x : B.M, n • x = 0) :
    ∀ x : (cok i).M, n • x = 0 := by
  intro x
  obtain ⟨b,rfl⟩ := (show Function.Surjective (proj i).map from i.map.range.mkQ_surjective) x
  rw [← map_nsmul,hk,map_zero]
end GlobalProof.FF.GlobalLong
end
