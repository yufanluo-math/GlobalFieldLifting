module

public import Unconditional.TsenTransfer

@[expose] public section


/-! Detection by Sylow subgroups, then vanishing for every finite
Galois extension of a curve function field over algebraically closed constants. -/
noncomputable section
namespace GlobalProof.FF.Tsen
open NewProof.Temporary.PT GlobalProof.FF.Brauer GroundTheory.FunctionField IntermediateField
set_option Elab.async false
set_option maxRecDepth 8000
set_option maxHeartbeats 1350000
variable {G A : Type} [Group G] [CommGroup A] [MulDistribMulAction G A]

def killed (z : G → G → A) (d : ℕ) : Prop :=
  ∃ b : G → A, ∀ g h, z g h ^ d = factor b g h

theorem killed.gcd {z : G → G → A} {d e : ℕ} (hd : killed z d) (he : killed z e) :
    killed z (Nat.gcd d e) := by
  obtain ⟨a,ha⟩ := hd
  obtain ⟨b,hb⟩ := he
  refine ⟨(a ^ Nat.gcdA d e) * (b ^ Nat.gcdB d e),fun g h => ?_⟩
  rw [← zpow_natCast,Nat.gcd_eq_gcd_ab,zpow_add,zpow_mul,zpow_mul,
    zpow_natCast,zpow_natCast,ha,hb,factor_mul]
  simp only [factor,Pi.pow_apply,smul_zpow',mul_zpow,div_zpow]

theorem detect (z : G → G → A)
    (h : ∀ p : ℕ, p.Prime → ∃ n, 0 < n ∧ ¬ p ∣ n ∧ killed z n) :
    ∃ b, ∀ g t, z g t = factor b g t := by
  classical
  obtain ⟨k,hk,_,ek⟩ := h 2 Nat.prime_two
  have hex : ∃ n : ℕ, 0 < n ∧ killed z n := ⟨k,hk,ek⟩
  let d := Nat.find hex
  have hd : 0 < d ∧ killed z d := Nat.find_spec hex
  have eq : d = 1 := by
    by_contra ne
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd ne
    obtain ⟨e,_,he,ee⟩ := h p hp
    have t : d ≤ Nat.gcd d e := Nat.find_min' hex
      ⟨Nat.gcd_pos_of_pos_left e hd.1,hd.2.gcd ee⟩
    have eq := le_antisymm t (Nat.le_of_dvd hd.1 (Nat.gcd_dvd_left d e))
    exact he (hpd.trans (eq.symm ▸ Nat.gcd_dvd_right d e))
  obtain ⟨a,ha⟩ := hd.2
  exact ⟨a,fun g t => by simpa only [eq,pow_one] using ha g t⟩

theorem split (C F E : Type) [Field C] [IsAlgClosed C] [Field F] [Algebra C F]
    [IsFunctionField C F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [IsGalois F E] : AllSplit F E := by
  intro z hz
  apply detect z
  intro p hp
  haveI : Fact p.Prime := ⟨hp⟩
  let P : Sylow p Gal(E/F) := Classical.arbitrary _
  let H : Subgroup Gal(E/F) := P
  let L := fixedField H
  letI : Algebra C L := ((algebraMap F L).comp (algebraMap C F)).toAlgebra
  haveI : IsScalarTower C F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  haveI : IsFunctionField C L := finite_extension C F L
  haveI : IsGalois L E := IsGalois.of_fixed_field E H
  have hs := pgroup C E _ L (P.isPGroup'.of_equiv (subgroupEquivAlgEquiv H)) le_rfl
  obtain ⟨b,hb⟩ := on_subgroup H hs z hz
  exact ⟨H.index,(by rw [H.index_eq_card]; exact Nat.card_pos),P.not_dvd_index,transfer H hz b hb⟩

#print axioms split
end GlobalProof.FF.Tsen
end
