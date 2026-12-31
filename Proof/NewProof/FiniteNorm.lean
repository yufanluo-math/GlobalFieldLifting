module

public import NewProof.FiniteCyclo
public import NewProof.TowerSeed
public import NewProof.MovingNumberArithmetic
public import NewProof.TemporaryPrepare

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! From the single norm requirement of (8.1) derive all finite
Frobenius requirements used in the mixed approximation argument. -/
noncomputable section
namespace NewProof.Number
open Matrix NewProof.Local IsLocalRing NewProof.Mixed NewProof.Graded
open NumberField
open IsDiscreteValuationRing (addVal)
open scoped Padic Classical
set_option maxRecDepth 6300
set_option maxHeartbeats 3000000

variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
    {p e s m N : ℕ} [Fact p.Prime] {ι R D : Type} [Fintype ι] [DecidableEq ι]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} {M : Orientation K} {Sa : Finset (Local.Place K)}
local notation "𝔪" => maximalIdeal R
local notation "κ" => ResidueField R
local notation "Γ" => Gal(Ω/K)
local notation "η" => cycloDigits K Ω p 2

variable [CommGroup D] {ρ : Gal(Ω/K) →* GL ι (ResidueField R)}
    {d : D →* Rˣ} {δ : Gal(Ω/K) →* D} {Q : ℤ_[p]ˣ} {f : ℤ_[p] →+* R}
    {i j : ι} {t : ℤ_[p] → SpecialLinearGroup ι R} {a w h r : ℕ}

open NewProof.Bootstrap
open NewProof.Moving.Number (lowCharacter nu low_eq)

structure Norm (ρ : Γ →* GL ι κ) (δ : Γ →* D) (Q : ℤ_[p]ˣ) (s e : ℕ) : Prop where
  pos : 0 < e
  ram : addVal R (p:R) = e
  size : 4*e ≤ s
  base : Q.val = 1+(p:ℤ_[p])^(s/e)
  mem : (1,1,Q) ∈ (ρ.prod (δ.prod (cyclotomic K Ω p))).range

omit [NumberField K] [IsAlgClosure K Ω] in
theorem Norm.goal (q : Norm ρ δ Q s e) (m : ℕ) (d : D →* Rˣ) (f : ℤ_[p] →+* R) :
    ∃ α, ρ α = 1 ∧ d (δ α) = 1 ∧ η α = 1 ∧ (wide K Ω m f α).val = proj 𝔪 m (f Q.val) := by
  obtain ⟨α,hα⟩ := q.mem
  obtain ⟨hp,hd⟩ := Prod.mk.inj (show (ρ α,δ α,cyclotomic K Ω p α) = (1,1,Q) from hα)
  obtain ⟨hd,hq⟩ := Prod.mk.inj hd
  refine ⟨α,hp,hd.symm ▸ map_one d,?_,?_⟩
  · apply Units.ext
    change PadicInt.toZModPow 2 (cyclotomic K Ω p α).val = 1
    rw [hq,q.base,map_add,map_one,add_eq_left]
    apply RingHom.mem_ker.mp
    rw [PadicInt.ker_toZModPow,Ideal.mem_span_singleton]
    exact pow_dvd_pow _ ((by decide : 2 ≤ 4).trans ((Nat.le_div_iff_mul_le q.pos).mpr q.size))
  · change proj 𝔪 m (f (cyclotomic K Ω p α).val) = _
    rw [hq]

omit [NumberField K] [IsAlgClosure K Ω] in
theorem Norm.height (q : Norm ρ δ Q s e)
    (B : Parameters R π p r h) (hp : Irreducible π) : h ≤ e := by
  have hu := B.ram
  rw [hp.maximalIdeal_eq,valuation_mem hp,q.ram] at hu
  exact_mod_cast hu

theorem small_supported (M : Orientation K) (hs : ContainsRequired p Sa) :
    (M.sites Ω).Supported Sa η := by
  intro b hb x hx
  exact (congrArg (Units.map (PadicInt.toZModPow 2).toMonoidHom)
    (M.cyclotomic_supported hs b hb x hx)).trans (map_one _)

theorem wide_supported (M : Orientation K) (hs : ContainsRequired p Sa) :
    (M.sites Ω).Supported Sa (wide K Ω m f) := by
  intro b hb x hx
  exact (congrArg (Units.map ((proj 𝔪 m).comp f).toMonoidHom)
    (M.cyclotomic_supported hs b hb x hx)).trans (map_one _)

theorem small_literature {iv : Inertia.Invariants (M.sites Ω) p}
    (ar : Moving.Number.Data (M.sites Ω) Sa (lowCharacter K Ω p) iv) :
    Temporary.Literature (M.sites Ω) Sa η (nu p) iv := by
  rw [low_eq] at ar
  exact ⟨ar.scalar,ar.compact⟩

#print axioms Norm.goal
#print axioms small_literature
end NewProof.Number
end
