module

public import NewProof.SelmerIntegralLocal
public import NewProof.SelmerLocalDuality
public import NewProof.SelmerTameEval

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# From tame matrices and the local presentation to one-prime data

The necessary relation for every pair in the two copies of H¹
follows from the selected norm. Both local evaluation maps are
proved bijective. The primal image uses the matrix calculation at
parameter zero and the same frame as the two global images.
-/

noncomputable section
namespace NewProof.Selmer.Triples.Setup.Patch.Enlargement
open Matrix LiftingAudit IsLocalRing
set_option maxRecDepth 9000
variable {R n D : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [Group D] [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace D] [DiscreteTopology D]
  {δ : D →* Rˣ} {J : Subgroup (GL n (ResidueField R) × D × ℤ_[p]ˣ)}
  {π : R} {i c : n} {A : Setup δ J π i c}
  {G : Type} [Group G] [TopologicalSpace G]
variable {Place : Type}
  {L : Place → Type} [∀ v, Group (L v)] [∀ v, TopologicalSpace (L v)]
  [Finite (ResidueField R)]
  [IsTopologicalGroup G] [∀ v, IsTopologicalGroup (L v)]
  {a₀ : ℕ}
  {M : A.Patch G L}
  [DecidableEq Place] {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  {N : A.Patch H L} {s : M.Selected} (U : Enlargement s N)

/-- The two ordinary facts on local inertia and local Tate duality. -/
structure LocalInput where
  kernel : Subgroup (L s.v)
  prime : Local.ProPrimeTo kernel p
  tame : Local.PrimaryTame kernel U.φ U.τ p (M.frob.norm s.v)
  duality : LocalDuality (N.pairing U.new) U.tc U.dc
    (rootLine π A.W A.target.distinct s.frame) (beta π A.W A.target.distinct s.frame)

omit [DecidableEq Place] [IsTopologicalGroup G] [∀ v, IsTopologicalGroup (L v)] in
theorem norm_one (s : M.Selected) : π ^ A.W ∣ (M.frob.norm s.v : R) - 1 := by
  have h := A.target.unit_one (high A)
  have e : principalAdicMk π A.W (algebraMap ℤ_[p] R A.Q₀.val) = principalAdicMk π A.W 1 := by
    rw [map_one]
    exact congrArg Units.val h
  have h₀ : π ^ A.W ∣ algebraMap ℤ_[p] R A.Q₀.val - 1 := by
    have hm := Ideal.Quotient.eq.mp e
    rwa [Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hm
  have hw : A.W ≤ A.L := (high A).trans A.long
  have hd := dvd_add ((pow_dvd_pow π hw).trans s.norm) h₀
  rwa [sub_add_sub_cancel] at hd

variable [CharP (ResidueField R) p]

omit [IsTopologicalGroup G] in
theorem tc_bijective (h : U.LocalInput) : Function.Bijective U.tc := by
  let T := (N.P.T A.W).restrict (N.loc s.v) (N.cont s.v)
  have : Finite T.M := (N.P.primal N.data.finiteT).finite A.W
  exact T.at_tame (U.trivial_T A.W (high A)) U.φ U.τ (Fact.out : p.Prime) A.target.irred
    h.prime h.tame (N.P.t_killed A.W) (norm_one s)

omit [IsTopologicalGroup G] in
theorem dc_bijective (h : U.LocalInput) : Function.Bijective U.dc := by
  let T := (N.P.Y A.W).restrict (N.loc s.v) (N.cont s.v)
  have : Finite T.M := (N.P.twisted N.data.finiteY).finite A.W
  exact T.at_tame (U.trivial_D A.W (high A)) U.φ U.τ (Fact.out : p.Prime) A.target.irred
    h.prime h.tame (N.P.y_killed A.W) (norm_one s)

def added (F' : N.Realization a₀) (h : U.LocalInput)
    (matrix : TameInFrame π A.W i c s.frame (F'.Z U.new) U.φ U.τ) : U.AtAdded where
  tate := h.duality.inCoordinates (U.tc_bijective h) (U.dc_bijective h)
  image := U.new_image F' matrix
  coordinates := LocalDuality.coordinates (U.tc_bijective h) (U.dc_bijective h) _

#print axioms added
end NewProof.Selmer.Triples.Setup.Patch.Enlargement
