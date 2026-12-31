module

public import NewProof.FiniteNorm

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Finite iteration over the actual absolute Galois group. The
arithmetic assumptions do not depend on the requested final height.
The marked image is measured on the full cyclotomic kernel. -/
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
variable [Finite D] [Finite (ResidueField R)] [CharP (ResidueField R) p]
    [IsAdicComplete (maximalIdeal R) R] [∀ n : ℕ, Finite (Graded.trunc (maximalIdeal R) n)]
    [Module (ZMod p) (R ⧸ maximalIdeal R)] [TopologicalSpace R]
    {S₀ S : Finset (Local.Place K)} {P₀ : Gal(Ω/K) →* GL ι (Graded.trunc (maximalIdeal R) h)}
    {mark : ι → Branch K Ω} {B : Parameters R π p r h}
    {iv : Inertia.Invariants (M.sites Ω) p}
    (Z : Anchor (M.sites Ω) Sa S₀ p π B.ht ρ (d.comp δ) P₀ mark B.zeta (PadicTag M p π))
local notation "X₀" => M.sites Ω

omit [Finite (ResidueField R)] [CharP (ResidueField R) p] in
theorem finite_iteration
    (pres : M.Presentations p) (req : ContainsRequired p Sa)
    (cheb : Chebotarev (M.sites Ω))
    (ar : Moving.Number.Data (M.sites Ω) Sa (lowCharacter K Ω p) iv)
    (win : Tower.Window p i π h) (hp : Irreducible π) (hij : i ≠ j)
    (hd : Function.Injective d) (q : Norm ρ δ Q s e)
    (reg : RegularMatrices f π s e i j Q.val t)
    (hN : h ≤ N) (avoid : Finset (Local.Place K)) :
    ∃ (S : Finset (Local.Place K)) (C : Γ →* GL ι (trunc 𝔪 N)),
      Stage X₀ S₀ S C ρ (d.comp δ) P₀ B.ht mark B.zeta
        (Z.tracked placeNorm s hij (f Q.val) t) ∧
      (∀ v ∈ S, v ∉ S₀ → v ∉ avoid) ∧ (M.sites Ω).Supported S δ ∧
      (Graded.joint ρ (d.comp δ) (cyclotomic K Ω p)).map C = gamma (layerIdeal 𝔪 N) 1 := by
  obtain ⟨L,lf,ln,lc,lt,ldt,w,t',b,c,u,hu,hpow,hw,hh,hbc,hb⟩ := win
  let : Algebra (ZMod p) L := (ZMod.castHom (dvd_refl p) L).toAlgebra
  let m := max (N+e) (max (s+1) (3*e))
  have hms : s < m := by unfold m; omega
  have hmn : N+e ≤ m := le_max_left _ _
  have hme : 3*e ≤ m := by unfold m; omega
  have he := q.height B hp
  have hq := q.size
  have hp' : (p:R) ∈ 𝔪 := Ideal.pow_le_self (Nat.ne_of_gt B.pos) B.ram
  have fields := Moving.Number.at_quotients pres req cheb ar
  obtain ⟨S,C,st,out,sd,full⟩ := Temporary.iterate (ε:=wide K Ω m f) Z hij hb hw hbc hh
    hpow hN hms hmn hp q.ram (by omega) (by omega) u hu B.val B.pow hd
    (wide_lc f hp') (wide_supported M req) (wide_ker f hp q.pos q.ram hme)
    (cyclo_lc 2) (small_supported M req) placeNorm (Orientation.primeData pres req)
    (wide_frob f req) (small_frob req) (small_literature ar) fields (q.goal m d f) reg avoid
  exact ⟨S,C,st,out,sd,full _ (M.cyclotomic_supported req)⟩

#print axioms finite_iteration
end NewProof.Number
end
