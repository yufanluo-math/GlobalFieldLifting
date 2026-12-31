module

public import GlobalProof.Moving
public import NewProof.FiniteNorm

@[expose] public section


/-!
# Finite iteration with the full cyclotomic kernel
-/
noncomputable section
namespace GlobalProof.FF
open NewProof Matrix NewProof.Local IsLocalRing NewProof.Mixed NewProof.Graded
open scoped Classical
set_option maxRecDepth 9500
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
variable {K : Type} [Field K]
local notation "Ω" => AlgebraicClosure K
open NewProof.Number (Norm wide wide_lc wide_ker)
open IsDiscreteValuationRing (addVal)
open scoped Padic
open NewProof.Moving.Number (lowCharacter nu low_eq)
set_option maxHeartbeats 3000000

variable {p e s m N : ℕ} [Fact p.Prime] {ι R D : Type} [Fintype ι] [DecidableEq ι]
    [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    {π : R} {M : Frame K} {Sa : Finset (FinPrime K)}
local notation "𝔪" => maximalIdeal R
local notation "κ" => ResidueField R
local notation "Γ" => Gal(AlgebraicClosure K/K)
local notation "η" => cycloDigits K Ω p 2

section
variable (f : ℤ_[p] →+* R)
theorem wide_frob (c : Cross K p) (b : GlobalProof.FF.Branch K)
    (_hb : M.sites.prime b ∉ Sa) :
    (wide K Ω m f (M.sites.φ b)).val = proj 𝔪 m (norm (M.sites.prime b):R) := by
  change proj 𝔪 m (f (cyclotomic K Ω p (M.sites.φ b)).val) = _
  rw [M.cyclotomic_norm c b,map_natCast]

theorem small_frob (c : Cross K p) (b : GlobalProof.FF.Branch K)
    (_hb : M.sites.prime b ∉ Sa) (he : η (M.sites.φ b) = 1) :
    (norm (M.sites.prime b) : ZMod (p^2)) = 1 := by
  have h : PadicInt.toZModPow 2 (cyclotomic K Ω p (M.sites.φ b)).val = 1 := congrArg Units.val he
  rwa [M.cyclotomic_norm c b,map_natCast] at h

end

section
variable {f : ℤ_[p] →+* R}
theorem wide_supported (M : Frame K) (c : Cross K p) :
    M.sites.Supported Sa (wide K Ω m f) := by
  intro b hb x hx
  exact (congrArg (Units.map ((proj 𝔪 m).comp f).toMonoidHom)
    (M.cyclotomic_supported c Sa b hb x hx)).trans (map_one _)

theorem small_literature {iv : Inertia.Invariants M.sites p}
    (ar : Moving.Number.Data M.sites Sa (lowCharacter K Ω p) iv) :
    Temporary.Literature M.sites Sa η (nu p) iv := by
  rw [low_eq] at ar
  exact ⟨ar.scalar,ar.compact⟩

end
variable [CommGroup D] {ρ : Gal(AlgebraicClosure K/K) →* GL ι (ResidueField R)}
    {d : D →* Rˣ} {δ : Gal(AlgebraicClosure K/K) →* D} {Q : ℤ_[p]ˣ} {f : ℤ_[p] →+* R}
    {i j : ι} {t : ℤ_[p] → SpecialLinearGroup ι R} {a w h r : ℕ}

open NewProof.Bootstrap
open NewProof.Moving.Number (lowCharacter nu low_eq)
variable [Finite D] [Finite (ResidueField R)] [CharP (ResidueField R) p]
    [IsAdicComplete (maximalIdeal R) R] [∀ n : ℕ, Finite (Graded.trunc (maximalIdeal R) n)]
    [Module (ZMod p) (R ⧸ maximalIdeal R)]
    {S₀ S : Finset (FinPrime K)} {P₀ : Gal(AlgebraicClosure K/K) →* GL ι (Graded.trunc (maximalIdeal R) h)}
    {mark : ι → GlobalProof.FF.Branch K} {B : Parameters R π p r h}
    {iv : Inertia.Invariants M.sites p}
    (Z : Anchor M.sites Sa S₀ p π B.ht ρ (d.comp δ) P₀ mark B.zeta (fun _ _ => True))
local notation "X₀" => M.sites

omit [Finite (ResidueField R)] [CharP (ResidueField R) p] in
theorem finite_iteration
    (cross : Cross K p) (tr : Transitive K)
    (cheb : Chebotarev M.sites)
    (ar : Moving.Number.Data M.sites Sa (lowCharacter K Ω p) iv)
    (win : Tower.Window p i π h) (hp : Irreducible π) (hij : i ≠ j)
    (hd : Function.Injective d) (q : Norm ρ δ Q s e)
    (reg : RegularMatrices f π s e i j Q.val t)
    (hN : h ≤ N) (avoid : Finset (FinPrime K)) :
    ∃ (S : Finset (FinPrime K)) (C : Γ →* GL ι (trunc 𝔪 N)),
      Stage X₀ S₀ S C ρ (d.comp δ) P₀ B.ht mark B.zeta
        (Z.tracked norm s hij (f Q.val) t) ∧
      (∀ v ∈ S, v ∉ S₀ → v ∉ avoid) ∧ M.sites.Supported S δ ∧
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
  have fields := at_quotients cross tr cheb ar
  let : CompactSpace Γ := ag_compact K
  obtain ⟨S,C,st,out,sd,full⟩ := Temporary.iterate (ε:=wide K Ω m f) Z hij hb hw hbc hh
    hpow hN hms hmn hp q.ram (by omega) (by omega) u hu B.val B.pow hd
    (wide_lc f hp') (wide_supported M cross) (wide_ker f hp q.pos q.ram hme)
    (cyclo_lc 2) (M.supported_high cross Sa 2) norm (fun b _ => M.primeData b cross)
    (wide_frob f cross) (small_frob cross) (small_literature ar) fields (q.goal m d f) reg avoid
  exact ⟨S,C,st,out,sd,full _ (M.cyclotomic_supported cross Sa)⟩

#print axioms finite_iteration
end GlobalProof.FF
end
