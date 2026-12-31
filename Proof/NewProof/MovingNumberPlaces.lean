module

public import NewProof.MovingNumberData
public import NewProof.LocalBase

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Arithmetic at a finite quotient of the absolute Galois group. -/
noncomputable section
namespace NewProof.Moving.Number
open NumberField NewProof.Local Matrix
set_option maxRecDepth 7700
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 50000
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  {p m : ℕ} [Fact p.Prime] {M : Orientation K} {Sa S : Finset (Local.Place K)}


open GroundTheory.ProfCoh in
theorem decomp_conjugate (M : Orientation K) : Conjugate (M.sites Ω) := by
  intro r t he
  cases r <;> cases t
  case finite.finite v i z v' i' z' =>
    obtain rfl : v' = v := Sum.inl.inj he
    obtain ⟨x,rfl⟩ := exists_eq_comp_of_normal i i'
    refine ⟨x⁻¹,?_⟩
    rintro _ ⟨u,rfl⟩
    exact ⟨atFin i u,⟨u,rfl⟩, by rw [inv_inv]; exact decompHom_comp i x u⟩
  case infinite.infinite w j w' j' =>
    obtain rfl : w' = w := Sum.inr.inj he
    obtain ⟨x,rfl⟩ := exists_eq_comp_of_normal j j'
    refine ⟨x⁻¹,?_⟩
    rintro _ ⟨u,rfl⟩
    exact ⟨atInf j u,⟨u,rfl⟩,by rw [inv_inv]; exact decompHom_comp j x u⟩
  all_goals cases he

omit [Fact p.Prime] in
theorem required_mono (req : ContainsRequired p Sa) (hs : Sa ⊆ S) :
    ContainsRequired p S :=
  ⟨fun v hv => hs (req.1 v hv),fun w => hs (req.2 w)⟩

theorem norm_congruence (v : Local.Place K) (he : (placeNorm v : ZMod m) = 1) :
    ∃ a, placeNorm v = 1 + m*a := by
  have hq : 1 ≤ placeNorm v := by
    cases v with
    | inr w => exact le_rfl
    | inl v => exact Nat.card_pos (α := 𝓞 K ⧸ v.asIdeal)
  rw [← Nat.cast_one (R := ZMod m)] at he
  obtain ⟨n,hn⟩ := (Nat.modEq_iff_dvd' hq).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp he).symm
  exact ⟨n,by omega⟩

variable [DecidableEq (Local.Place K)] {Γ : Type} [Group Γ] [Finite Γ]
  {σ : Gal(Ω/K) →* Γ} {χ : Γ →* (ZMod m)ˣ} {ε : Gal(Ω/K) →* (ZMod m)ˣ}
  {inv : Inertia.Invariants (M.sites Ω) m} [NeZero m]

theorem arithmetic_at (D : M.Presentations p) (req : ContainsRequired p Sa)
    (cheb : Chebotarev (M.sites Ω)) (ar : Data (M.sites Ω) Sa ε inv)
    (hs : Sa ⊆ S) (onto : Function.Surjective σ) (lc : IsLocallyConstant σ)
    (sup : (M.sites Ω).Supported S σ) (he : χ.comp σ = ε) (hm : ∃ k, m = p^k)
    (norm : ∀ b, (M.sites Ω).prime b ∉ Sa →
      (ε ((M.sites Ω).φ b)).val = (placeNorm ((M.sites Ω).prime b) : ZMod m))
    (h4 : p = 2 → σ.ker ≤ (cycloDigits K Ω p 2).ker) :
    ArithmeticAt (M.sites Ω) σ χ p S := by
  have hS := required_mono req hs
  refine ar.arithmeticAt hs onto lc sup he hm M.cover (decomp_conjugate M) cheb
    (fun b hb => M.frob_splits lc S hS.2 b hb (sup b hb)) (M.inertia_facts D hS)
    (M.free S hS.2) ?_
  intro b hb sp
  have hf : σ ((M.sites Ω).φ b) = 1 := sp ((M.sites Ω).φmem b)
  have hq : (placeNorm ((M.sites Ω).prime b) : ZMod m) = 1 := by
    rw [← norm b (fun e => hb (hs e)),← he,MonoidHom.comp_apply,hf,map_one]
    rfl
  refine ⟨_,norm_congruence _ hq,M.tame_relation D hS b hb,⟨M.primeData D hS b hb⟩,hq,?_⟩
  intro _ hp
  obtain ⟨a,ha⟩ := M.unity hS 2 b hb (h4 hp (show (M.sites Ω).φ b ∈ σ.ker from hf))
  rw [ha,hp,show (2:ℕ)^2 = 4 by rfl,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,
    add_zero,Nat.cast_one]

#print axioms arithmetic_at
end NewProof.Moving.Number
