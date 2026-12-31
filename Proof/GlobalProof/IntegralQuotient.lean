module

public import GlobalProof.Reductions

@[expose] public section


/-!
# The integral lift on G_{K,S}

Use the same field, integer ring, residue embedding, and tensor-product
comparison as in the main statement. Choose S first and take all
reductions of the resulting continuous representation on the one quotient.
-/
noncomputable section
namespace GlobalProof.FF
open Matrix IsLocalRing
open scoped MatrixGroups Padic TensorProduct
set_option maxRecDepth 10000
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 220000

variable {K k : Type} [Field K] [Field k] [Finite k] {p n : ℕ} [Fact p.Prime] [CharP k p]
    {ρ₀ : Gal(AlgebraicClosure K/K) →* GL (Fin n) k}
local notation "Y" => GlobalProof.FF.places K

def QuotientConclusion (p : ℕ) [Fact p.Prime] {K k : Type} [Field K] [Field k] [Finite k]
    [CharP k p] {n : ℕ} (ρ₀ : Gal(AlgebraicClosure K/K) →* GL (Fin n) k) : Prop :=
  ∃ (E : Type) (_ : Field E) (_ : CharZero E) (_ : Algebra (FractionRing (WittVector p k)) E)
    (_ : Algebra ℚ_[p] (FractionRing (WittVector p k))) (_ : Algebra ℚ_[p] E) (_ : Algebra ℤ_[p] E),
    IsLocalization.Away ((p) : (WittVector p k)) (FractionRing (WittVector p k)) ∧
    Module.Finite ℚ_[p] (FractionRing (WittVector p k)) ∧ Module.Finite (FractionRing (WittVector p k)) E ∧ Module.Finite ℚ_[p] E ∧
    IsScalarTower ℚ_[p] (FractionRing (WittVector p k)) E ∧ IsScalarTower ℤ_[p] ℚ_[p] E ∧
    let R := ↥(integralClosure ℤ_[p] E)
    ∃ (_ : IsDiscreteValuationRing R),
      letI : TopologicalSpace R := (maximalIdeal R).adicTopology
      IsAdicComplete (maximalIdeal R) R ∧ Module.Finite ℤ_[p] R ∧
      Finite (ResidueField R) ∧ CharP (ResidueField R) (p) ∧
      ∃ (j : (WittVector p k) →+* R) (i : k →+* ResidueField R)
        (S : Finset (FinPrime K)) (ρ : (GlobalProof.FF.places K).group S →* GL (Fin n) R),
        Function.Injective j ∧ Function.Injective i ∧
        (∀ x : (WittVector p k), algebraMap R E (j x) = algebraMap (FractionRing (WittVector p k)) E (algebraMap (WittVector p k) (FractionRing (WittVector p k)) x)) ∧
        (∀ x : (WittVector p k), residue R (j x) = i (WittVector.constantCoeff x)) ∧
        S.Nonempty ∧ Continuous ρ ∧ Compatible S ρ ∧
        (∀ v ∉ S, Unramified ρ₀ v) ∧
        (∀ g, ∀ a b : Fin n, residue R ((ρ ((GlobalProof.FF.places K).proj S g)).val a b) = i ((ρ₀ g).val a b)) ∧
        (letI : Algebra k (ResidueField R) := i.toAlgebra
         ∃ e : (ResidueField R ⊗[k] (Fin n → k)) ≃ₗ[ResidueField R] (Fin n → ResidueField R),
           (∀ t x a, e (t ⊗ₜ[k] x) a = i (x a) * t) ∧
           ∀ g z, e ((Matrix.toLin' (ρ₀ g).val).baseChange (ResidueField R) z) =
             Matrix.toLin' (GeneralLinearGroup.map (residue R) (ρ ((GlobalProof.FF.places K).proj S g))).val (e z))

theorem on_one_quotient (h : Conclusion p ρ₀) : QuotientConclusion p ρ₀ := by
  obtain ⟨E,ef,ec,ea,ab,ae,az,lo,fb,fe,em,ts,es,D,hh⟩ := h
  let R := ↥(integralClosure ℤ_[p] E)
  let : TopologicalSpace R := (maximalIdeal R).adicTopology
  obtain ⟨hc,hf,fr,cr,j,i,U,hj,hi,hj₁,hj₂,hU,hr,t,S,hn,hs⟩ := hh
  have hu : ∀ v ∉ S, Unramified ρ₀ v := by
    intro v hv w hw x hx
    have e := hs v hv w hw x hx
    apply Units.ext
    ext a b
    apply hi
    refine (hr x.val a b).symm.trans ?_
    refine (congrArg (fun mat : GL (Fin n) R => residue R (mat.val a b)) e).trans ?_
    change residue R ((1 : Matrix (Fin n) (Fin n) R) a b) =
      i ((1 : Matrix (Fin n) (Fin n) k) a b)
    by_cases hab : a = b <;> simp [Matrix.one_apply,hab]
  obtain ⟨V,hV,cv,compat⟩ := descend_integral S U hs hU rfl hc
  subst U
  exact ⟨E,ef,ec,ea,ab,ae,az,lo,fb,fe,em,ts,es,D,hc,hf,fr,cr,
    j,i,S,V,hj,hi,hj₁,hj₂,hn,cv,compat,hu,hr,t⟩

theorem of_one_quotient (h : QuotientConclusion p ρ₀) : Conclusion p ρ₀ := by
  obtain ⟨E,ef,ec,ea,ab,ae,az,lo,fb,fe,em,ts,es,D,hh⟩ := h
  let R := ↥(integralClosure ℤ_[p] E)
  let : TopologicalSpace R := (maximalIdeal R).adicTopology
  obtain ⟨hc,hf,fr,cr,j,i,S,V,hj,hi,hj₁,hj₂,hn,cv,_,_,hr,t⟩ := hh
  refine ⟨E,ef,ec,ea,ab,ae,az,lo,fb,fe,em,ts,es,D,hc,hf,fr,cr,
    j,i,V.comp ((Y).proj S),hj,hi,hj₁,hj₂,cv.comp ((Y).quotient S).continuous,hr,t,S,hn,?_⟩
  apply support_all.mp
  intro v hv x hx
  rw [MonoidHom.comp_apply,(Y).kill S v hv x hx,map_one]

#print axioms on_one_quotient
#print axioms of_one_quotient
end GlobalProof.FF
end
