module

public import NewProof.MovingNumberCharacters
public import NewProof.MixedSmall

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Moving on the cyclotomic and matrix quotients of a number field

The two characters coincide with the projections in the truncation
construction. Every intermediate small quotient retaining the first
two cyclotomic digits is covered, independently of the support.
-/
noncomputable section
namespace NewProof.Moving.Number
open NumberField NewProof.Local Matrix
set_option maxRecDepth 7700
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 50000
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  {p m : ℕ} [Fact p.Prime] {M : Orientation K} {Sa S : Finset (Local.Place K)}


variable [DecidableEq (Local.Place K)]
  {inv : Inertia.Invariants (M.sites Ω) p}

theorem at_quotients (D : M.Presentations p) (req : ContainsRequired p Sa)
    (cheb : Chebotarev (M.sites Ω)) (ar : Data (M.sites Ω) Sa (lowCharacter K Ω p) inv) :
    Mixed.AtQuotients (M.sites Ω) Sa (cycloDigits K Ω p 2) p := by
  intro T sub Γ _ _ σ onto lc sup incl
  let f := σ.liftOfSurjective onto ⟨cycloDigits K Ω p 2,incl⟩
  have hf : f.comp σ = cycloDigits K Ω p 2 := MonoidHom.liftOfRightInverse_comp _ _ _ _
  refine ⟨(nu p).comp f,arithmetic_at D req cheb ar sub onto lc sup ?_ ⟨1,pow_one p |>.symm⟩
    (norm_low req) (fun _ => incl)⟩
  rw [MonoidHom.comp_assoc,hf,low_eq]

variable {r : ℕ} {inv' : Inertia.Invariants (M.sites Ω) (p^r)}
  {ι k : Type} [Fintype ι] [DecidableEq ι] [Field k] [Finite k]

theorem arithmetic_low (D : M.Presentations p) (req : ContainsRequired p Sa)
    (cheb : Chebotarev (M.sites Ω)) (ar : Data (M.sites Ω) Sa (lowCharacter K Ω p) inv)
    (sub : Sa ⊆ S) (A : Gal(Ω/K) →* GL ι k) (lc : IsLocallyConstant A)
    (sup : (M.sites Ω).Supported S A) (hr : 1 ≤ r) (hr4 : p = 2 → 2 ≤ r) :
    ArithmeticAt (M.sites Ω) (quotient A p r) (low A p r hr) p S :=
  arithmetic_at D req cheb ar sub (joint A p r).rangeRestrict_surjective (quotient_lc lc r)
    (supported (required_mono req sub) sup) (low_comp_eq hr)
    ⟨1,(pow_one p).symm⟩ (norm_low req) (quotient_four hr4)

theorem arithmetic_high (D : M.Presentations p) (req : ContainsRequired p Sa)
    (cheb : Chebotarev (M.sites Ω)) (ar : Data (M.sites Ω) Sa (cycloDigits K Ω p r) inv')
    (sub : Sa ⊆ S) (A : Gal(Ω/K) →* GL ι k) (lc : IsLocallyConstant A)
    (sup : (M.sites Ω).Supported S A) (hr4 : p = 2 → 2 ≤ r) :
    ArithmeticAt (M.sites Ω) (quotient A p r) (high A p r) p S :=
  arithmetic_at D req cheb ar sub (joint A p r).rangeRestrict_surjective (quotient_lc lc r)
    (supported (required_mono req sub) sup) (high_comp A r)
    ⟨r,rfl⟩ (norm_high req r) (quotient_four hr4)

#print axioms at_quotients
#print axioms arithmetic_low
#print axioms arithmetic_high
end NewProof.Moving.Number
