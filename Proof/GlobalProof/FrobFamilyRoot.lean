module

public import NewProof.GradedRegularMatrix

@[expose] public section


/-!
# The selected square root in Lemma 8.1

The Hensel argument and both cases of the precision estimate are
imported from the verified number-field construction.
-/
noncomputable section
namespace GlobalProof.FF.FrobFamily
open IsDiscreteValuationRing NewProof.Graded
open scoped Classical
set_option maxRecDepth 8500
set_option maxHeartbeats 1400000
variable {p e s : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {π : R}

def Root (Q : ℤ_[p]) (b : ℤ_[p]ˣ) : Prop :=
  (b:ℤ_[p]) ^ 2 = Q ∧
    (if p = 2 then (4 : ℤ_[p]) ∣ (b:ℤ_[p])-1 else (p:ℤ_[p]) ∣ (b:ℤ_[p])-1)

/-- Only the restriction to the specified neighborhood will be used. -/
def root (Q : ℤ_[p]) : ℤ_[p]ˣ :=
  if h : ∃ b, Root Q b then Classical.choose h else 1

def imageRoot (f : ℤ_[p] →+* R) (Q : ℤ_[p]) : Rˣ := Units.map f.toMonoidHom (root Q)

theorem root_of_gap (f : ℤ_[p] →+* R) (he : 0 < e) (hp : addVal R (f (p:ℤ_[p])) = e)
    (hs : e*3 ≤ s) {Q : ℤ_[p]} (hgap : addVal R (f Q - 1) = s) :
    Root Q (root Q) ∧ (∀ b, Root Q b → b = root Q) := by
  have hd : (p:ℤ_[p])^3 ∣ Q-1 := by
    apply padic_cube_divides_of_image_depth f he hp
    rw [map_sub,map_one,hgap]
    exact ENat.natCast_le_natCast.mpr hs
  obtain ⟨a,ha,hu,hb,uniq⟩ := padic_square_root_branch hd
  have hex : ∃ b, Root Q b := ⟨hu.unit,ha,hb⟩
  have h : Root Q (root Q) := by
    rw [root,dif_pos hex]
    exact hex.choose_spec
  exact ⟨h,fun b H => Units.ext ((uniq b H.1 H.2).trans (uniq _ h.1 h.2).symm)⟩

omit [IsDomain R] [IsDiscreteValuationRing R] in
theorem imageRoot_sq (f : ℤ_[p] →+* R) {Q : ℤ_[p]} (h : Root Q (root Q)) :
    (imageRoot f Q:R)^2 = f Q := by
  change (f (root Q:ℤ_[p]))^2 = f Q
  rw [← map_pow,h.1]

theorem root_deep (f : ℤ_[p] →+* R) (he : 0 < e) (hp : addVal R (f (p:ℤ_[p])) = e)
    (hπ : Irreducible π) (hs : 4*e ≤ s) {Q : ℤ_[p]} (hgap : addVal R (f Q - 1) = s)
    (h : Root Q (root Q)) :
    π^(s-e) ∣ (imageRoot f Q:R) - 1 := by
  have h1 : Root 1 (1 : ℤ_[p]ˣ) := by simp [Root]
  have hprec : π^s ∣ f ((root Q:ℤ_[p])^2) - f (((1:ℤ_[p]ˣ):ℤ_[p])^2) := by
    rw [h.1,Units.val_one,one_pow,map_one,← addVal_le_iff_dvd,hπ.addVal_pow,hgap]
  have hn := padic_square_roots_precision f he hp hπ (m:=s-e) (by omega) 1 (root Q) h1.2 h.2 hprec
  rw [Units.val_one,map_one] at hn
  exact hn

theorem root_precision (f : ℤ_[p] →+* R) (he : 0 < e) (hp : addVal R (f (p:ℤ_[p])) = e)
    (hπ : Irreducible π) {Q₀ Q : ℤ_[p]} (h₀ : Root Q₀ (root Q₀)) (h : Root Q (root Q))
    {L : ℕ} (hl : e ≤ L) (hd : π^L ∣ f Q - f Q₀) :
    π^(L-e) ∣ (imageRoot f Q:R) - (imageRoot f Q₀:R) := by
  apply padic_square_roots_precision f he hp hπ (L:=L) (m:=L-e) (by omega)
    (root Q₀) (root Q) h₀.2 h.2
  rw [h.1,h₀.1]
  exact hd

#print axioms root_of_gap
#print axioms root_precision
#print axioms root_deep
end GlobalProof.FF.FrobFamily
end
