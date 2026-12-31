module

public import MarkedToralTameRootCompatibility433

@[expose] public section


/-! The prime-to-residue-characteristic Kummer coordinates on the chosen
separable closure are directed. Their common kernel is the true wild
inertia group, by the description of the actual maximal tame field. -/
noncomputable section
namespace LiftingAudit.MarkedToralNativeInertia
open IsLocalRing ValuativeRel GroundTheory.LocalField IntermediateField
set_option Elab.async false
set_option maxHeartbeats 1200000
variable {F Ω : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field Ω] [Algebra F Ω] [IsSepClosure F Ω]
local notation "I" => inertiaGroup F Ω
local notation "W" => wildInertiaGroup F Ω
abbrev Level (F : Type) [Field F] [ValuativeRel F] := {n : ℕ+ // ((n : ℕ) : 𝓀[F])≠0}
variable (v : 𝒪[F]) (hv : Irreducible v)
def chosenRoot (i : Level F) : Ωˣ := Classical.choose (exists_uniformizer_root (Ω := Ω) v hv (i.val : ℕ) i.property)
theorem chosenRoot_pow (i : Level F) : (chosenRoot (Ω := Ω) v hv i : Ω)^(i.val : ℕ)=algebraMap F Ω (v : F) :=
  Classical.choose_spec (exists_uniformizer_root (Ω := Ω) v hv (i.val : ℕ) i.property)
def reading (i : Level F) : I →* rootsOfUnity (i.val : ℕ) Ω :=
  coordinate v (i.val : ℕ) i.property (chosenRoot v hv i) (chosenRoot_pow v hv i)
theorem reading_locallyConstant (i : Level F) : IsLocallyConstant (reading (Ω := Ω) v hv i) :=
  coordinate_locallyConstant v _ _ _ _

theorem reading_directed (i j : Level F) : ∃ k : Level F,
    (reading (Ω := Ω) v hv k).ker≤(reading v hv i).ker ∧ (reading (Ω := Ω) v hv k).ker≤(reading v hv j).ker := by
  let k : Level F := ⟨i.val*j.val,by simpa only [PNat.mul_coe,Nat.cast_mul] using mul_ne_zero i.property j.property⟩
  exact ⟨k,coordinate_ker_le_of_dvd v _ i.property _ (chosenRoot_pow v hv i) _ k.property (dvd_mul_right _ _) _ (chosenRoot_pow v hv k),
    coordinate_ker_le_of_dvd v _ j.property _ (chosenRoot_pow v hv j) _ k.property (dvd_mul_left _ _) _ (chosenRoot_pow v hv k)⟩

variable [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension F Ω]
theorem reading_surjective (i : Level F) : Function.Surjective (reading (Ω := Ω) v hv i) :=
  coordinate_surjective v hv _ _ _ _

theorem wild_of_all_readings (g : I) (hg : ∀ i : Level F, reading v hv i g=1) : g.val∈W := by
  let : IsSepClosed Ω := IsSepClosure.sep_closed F
  have all (m : ℕ) (hm : m.Coprime (ringChar 𝓀[F])) (x : Ω) (hx : x^m=algebraMap F Ω (v : F)) : g.val x=x := by
    have hp := natCast_residueField_ne_zero_of_coprime (K := F) hm
    have hmpos := Nat.pos_of_ne_zero (ne_zero_of_coprime_ringChar hm)
    let i : Level F := ⟨⟨m,hmpos⟩,hp⟩
    have hx0 : x≠0 := by
      intro h
      rw [h,zero_pow hmpos.ne'] at hx
      exact (_root_.map_ne_zero (algebraMap F Ω)).2 (fun h => hv.ne_zero (Subtype.ext h)) hx.symm
    let δ := Units.mk0 x hx0
    have hle := coordinate_ker_le_of_dvd v m hp δ hx m hp (dvd_refl m) (chosenRoot v hv i) (chosenRoot_pow v hv i)
    exact (coordinate_eq_one_iff v m hp δ hx g).mp (hle (hg i))
  apply (IntermediateField.mem_fixingSubgroup_iff (tameExtension F Ω) g.val).mpr
  intro x hx
  rw [tameExtension_eq_adjoin hv] at hx
  refine IntermediateField.adjoin_induction F (p := fun y _ => g.val y=y) ?_ (fun a => g.val.commutes a)
    (fun a b _ _ ha hb => by rw [map_add,ha,hb]) (fun a _ ha => by rw [map_inv₀,ha])
    (fun a b _ _ ha hb => by rw [map_mul,ha,hb]) hx
  intro y hy
  rcases hy with ur | ⟨m,hm,h⟩
  · exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp g.property y (unramifiedRoots_subset_maximalUnramifiedExtension ur)
  · exact all m hm y h

#print axioms reading_directed
#print axioms reading_surjective
#print axioms wild_of_all_readings
end LiftingAudit.MarkedToralNativeInertia
