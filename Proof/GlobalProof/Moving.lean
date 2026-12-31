module

public import GlobalProof.Scalar
public import NewProof.MovingNumberArithmetic

@[expose] public section


/-!
# Simultaneous auxiliary primes for finite quotients of the function field group
-/
noncomputable section
namespace GlobalProof.FF
open NewProof NewProof.Local NewProof.Moving NewProof.Moving.Number Matrix
open scoped Classical
set_option maxRecDepth 9500
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K
variable {p m : ℕ} [Fact p.Prime] {M : Frame K} {Sa S : Finset (FinPrime K)}

section
variable [DecidableEq (FinPrime K)] {Γ : Type} [Group Γ] [Finite Γ]
  {σ : Gal(AlgebraicClosure K/K) →* Γ} {χ : Γ →* (ZMod m)ˣ} {ε : Gal(AlgebraicClosure K/K) →* (ZMod m)ˣ}
  {inv : Inertia.Invariants M.sites m} [NeZero m]

theorem curve_arithmetic_at (c : Cross K p) (tr : Transitive K)
    (cheb : Chebotarev M.sites) (ar : Data M.sites Sa ε inv)
    (hs : Sa ⊆ S) (onto : Function.Surjective σ) (lc : IsLocallyConstant σ)
    (sup : M.sites.Supported S σ) (he : χ.comp σ = ε) (hm : ∃ k, m = p^k)
    (readNorm : ∀ b, M.sites.prime b ∉ Sa →
      (ε (M.sites.φ b)).val = (norm (M.sites.prime b) : ZMod m))
    (h4 : p = 2 → σ.ker ≤ (cycloDigits K Ω p 2).ker) :
    ArithmeticAt M.sites σ χ p S := by
  refine ar.arithmeticAt hs onto lc sup he hm M.cover (M.conjugate tr) cheb
    (fun b hb => M.frob_splits lc b (sup b hb)) (M.inertia_facts c tr S)
    (fun b _ => M.free b) ?_
  intro b hb sp
  have hf : σ (M.sites.φ b) = 1 := sp (M.sites.φmem b)
  have hq : (norm (M.sites.prime b) : ZMod m) = 1 := by
    rw [← readNorm b (fun e => hb (hs e)),← he,MonoidHom.comp_apply,hf,map_one]
    rfl
  refine ⟨_,Frame.norm_one _ _ (M.norm_gt _).le hq,M.tame_relation c b,⟨M.primeData b c⟩,hq,?_⟩
  intro _ hp
  obtain ⟨a,ha⟩ := M.unity c 2 b (h4 hp (show M.sites.φ b ∈ σ.ker from hf))
  rw [ha,hp,show (2:ℕ)^2 = 4 by rfl,Nat.cast_add,Nat.cast_mul,ZMod.natCast_self,zero_mul,
    add_zero,Nat.cast_one]

#print axioms curve_arithmetic_at
end

theorem norm_low (c : Cross K p)
    (b : GlobalProof.FF.Branch K) (_hb : M.sites.prime b ∉ Sa) :
    (lowCharacter K Ω p (M.sites.φ b)).val = (norm (M.sites.prime b) : ZMod p) := by
  change PadicInt.toZMod (cyclotomic K Ω p (M.sites.φ b)).val = _
  rw [M.cyclotomic_norm c b,map_natCast]

theorem norm_high (c : Cross K p) (r : ℕ)
    (b : GlobalProof.FF.Branch K) (_hb : M.sites.prime b ∉ Sa) :
    (cycloDigits K Ω p r (M.sites.φ b)).val =
      (norm (M.sites.prime b) : ZMod (p^r)) := by
  change PadicInt.toZModPow r (cyclotomic K Ω p (M.sites.φ b)).val = _
  rw [M.cyclotomic_norm c b,map_natCast]


section
variable {ι k : Type} [Fintype ι] [DecidableEq ι] [Field k]
  {A : Gal(AlgebraicClosure K/K) →* GL ι k} {r : ℕ}

theorem quotient_supported (c : Cross K p) (sup : M.sites.Supported S A) :
    M.sites.Supported S (quotient A p r) := by
  intro b hb x hx
  have hu := M.cyclotomic_supported c S b hb x hx
  refine Subtype.ext (show joint A p r x = 1 from Prod.ext (sup b hb x hx) ?_)
  exact (congrArg (Units.map (PadicInt.toZModPow r).toMonoidHom) hu).trans (map_one _)

end
variable [DecidableEq (FinPrime K)]
  {inv : Inertia.Invariants M.sites p}

theorem at_quotients (c : Cross K p) (tr : Transitive K)
    (cheb : Chebotarev M.sites) (ar : Data M.sites Sa (lowCharacter K Ω p) inv) :
    Mixed.AtQuotients M.sites Sa (cycloDigits K Ω p 2) p := by
  intro T sub Γ _ _ σ onto lc sup incl
  let f := σ.liftOfSurjective onto ⟨cycloDigits K Ω p 2,incl⟩
  have hf : f.comp σ = cycloDigits K Ω p 2 := MonoidHom.liftOfRightInverse_comp _ _ _ _
  refine ⟨(nu p).comp f,curve_arithmetic_at c tr cheb ar sub onto lc sup ?_ ⟨1,pow_one p |>.symm⟩
    (norm_low c) (fun _ => incl)⟩
  rw [MonoidHom.comp_assoc,hf,low_eq]

variable {r : ℕ} {inv' : Inertia.Invariants M.sites (p^r)}
  {ι k : Type} [Fintype ι] [DecidableEq ι] [Field k] [Finite k]

theorem arithmetic_low (c : Cross K p) (tr : Transitive K)
    (cheb : Chebotarev M.sites) (ar : Data M.sites Sa (lowCharacter K Ω p) inv)
    (sub : Sa ⊆ S) (A : Gal(AlgebraicClosure K/K) →* GL ι k) (lc : IsLocallyConstant A)
    (sup : M.sites.Supported S A) (hr : 1 ≤ r) (hr4 : p = 2 → 2 ≤ r) :
    ArithmeticAt M.sites (quotient A p r) (low A p r hr) p S :=
  curve_arithmetic_at c tr cheb ar sub (joint A p r).rangeRestrict_surjective (quotient_lc lc r)
    (quotient_supported c sup) (low_comp_eq hr)
    ⟨1,(pow_one p).symm⟩ (norm_low c) (quotient_four hr4)

theorem arithmetic_high (c : Cross K p) (tr : Transitive K)
    (cheb : Chebotarev M.sites) (ar : Data M.sites Sa (cycloDigits K Ω p r) inv')
    (sub : Sa ⊆ S) (A : Gal(AlgebraicClosure K/K) →* GL ι k) (lc : IsLocallyConstant A)
    (sup : M.sites.Supported S A) (hr4 : p = 2 → 2 ≤ r) :
    ArithmeticAt M.sites (quotient A p r) (high A p r) p S :=
  curve_arithmetic_at c tr cheb ar sub (joint A p r).rangeRestrict_surjective (quotient_lc lc r)
    (quotient_supported c sup) (high_comp A r)
    ⟨r,rfl⟩ (norm_high c r) (quotient_four hr4)

#print axioms at_quotients
#print axioms arithmetic_low
#print axioms arithmetic_high
end GlobalProof.FF
end
