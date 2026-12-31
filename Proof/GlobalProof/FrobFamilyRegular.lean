module

public import GlobalProof.FrobFamilyApplication
public import GlobalProof.FrobFamilyNorm
public import NewProof.LocalRegularFamily

@[expose] public section


/-!
# Lemma 9.3 at the centres obtained from Lemma 8.2

The old and new tame presentations need not agree. Pull back the
family, then identify the centre by tame uniqueness after checking
that both representations kill the prescribed wild subgroup.
-/
noncomputable section
namespace GlobalProof.FF.TameBounds
open NewProof Matrix NewProof.Graded NewProof.Mixed
set_option maxRecDepth 11000
set_option maxHeartbeats 5400000
set_option synthInstance.maxHeartbeats 190000

open NewProof.Local LiftingAudit IsLocalRing IsDiscreteValuationRing

variable {R n : Type} [CommRing R] [Fintype n] [DecidableEq n]
  [IsDomain R] [IsDiscreteValuationRing R] {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
  [TopologicalSpace R] [IsTopologicalRing R] {π : R} {i c : n} {w s e : ℕ}
  {Q₀ : ℤ_[p]} {t : ℤ_[p] → SpecialLinearGroup n R}
  [Finite (ResidueField R)] [CharP (ResidueField R) p]
  [IsAdicComplete (principalAdicIdeal π) R]
  {H G P B : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [Group G] [TopologicalSpace G] {X : Sites G P B} {b : B}
  {N : Subgroup H} [N.Normal] {q : ℕ} {φ τ : H}

theorem regular_family_from_source (u : PrimaryTame N φ τ p q)
    (a : H ≃* X.decomp b) (ha : Continuous a.symm)
    (af : a φ = Mixed.localFrob X b) (atame : a τ = Mixed.localTame X b)
    (hπ : Irreducible π) (hi : IsAdic (principalAdicIdeal π)) (hw : 0 < w)
    (hd : w ≤ s-e) (hic : i ≠ c) (reg : Matrices (algebraMap ℤ_[p] R) π s e i c Q₀ t)
    (T : Mixed.PrimeData X b p q) (σ : X.decomp b →* GL n R) (hc : Continuous σ)
    (hr : Mixed.RegularSite X b T s hic (algebraMap ℤ_[p] R Q₀) t σ) :
    Nonempty (Family π w (AuxTame.depth (s + maxGap R (Fintype.card n)) w) (Fintype.card n ^ 2 - 1) σ) := by
  obtain ⟨h,hk,U,y,hy,hfσ,htσ⟩ := hr
  have hp : (p : R) ∈ IsLocalRing.maximalIdeal R :=
    (residue_eq_zero_iff _).mp (by rw [map_natCast,CharP.cast_eq_zero])
  have hv : (s : ℕ∞) < addVal R (algebraMap ℤ_[p] R (q : ℤ_[p]) -
      algebraMap ℤ_[p] R Q₀) := by rw [map_natCast]; exact h
  have hy' : y ∈ IsLocalRing.maximalIdeal R := by
    have hy'' := (Mixed.valuation_mem (a:=1) hπ y).mpr (by simpa using hy)
    rwa [pow_one,← hπ.maximalIdeal_eq] at hy''
  obtain ⟨⟨x,diag,det,ratio,gap,_⟩,deep,_⟩ := reg _ hv
  rw [map_natCast] at ratio
  obtain ⟨ρ,F,hφ,hτ,member,_⟩ := TameBounds.lemma_9_3 u hπ hi hp hw
    (hd.trans (Nat.sub_le _ _)) hic det ratio gap hy'
  have phi : ρ φ = SpecialLinearGroup.toGL (t (q : ℤ_[p])) := by
    rw [hφ]
    exact Units.ext diag.symm
  have tau : ρ τ = SpecialLinearGroup.toGL (SpecialLinearGroup.transvection hic y) :=
    hτ.trans (Units.ext rfl)
  have hf : GeneralLinearGroup.map (residue R) (ρ φ) = 1 := by
    rw [phi]
    have hf' : SpecialLinearGroup.toGL (t (q : ℤ_[p])) ∈ Graded.principal (Ideal.span {π}) 1 :=
      Graded.mem_principal.mpr (deep.weaken ((show 1 ≤ w from hw).trans hd))
    rw [Graded.principal_eq_ker (q := residue R) (by rw [ker_residue,hπ.maximalIdeal_eq])] at hf'
    exact hf'
  have ht : GeneralLinearGroup.map (residue R) (ρ τ) = 1 := by
    rw [hτ]
    apply Units.ext
    change (residue R).mapMatrix (AuxTame.Y hic y).val = 1
    rw [AuxTame.Y_val,map_add,map_one,AuxTame.map_smul_matrix,
      (residue_eq_zero_iff _).mpr hy',zero_smul,add_zero]
  have hres := u.residual_one hπ hi (F.continuous _ F.center)
    (member ρ F.center).1 hf ht

  let η := (NewProof.Local.Frame.representation U ρ).comp a.symm.toMonoidHom
  let V : Family π w (AuxTame.depth (s + maxGap R (Fintype.card n)) w) (Fintype.card n ^ 2 - 1) η :=
    (F.conjugate U).pull a.symm.toMonoidHom a.symm.surjective ha hπ.ne_zero
  have he := V.continuous η V.center
  have hwe : T.tame.W ≤ η.ker := by
    refine wild_kernel hπ hi T.coprime (fun A => T.tame.wild A) he ?_
    intro g _
    change GeneralLinearGroup.map _ (U * ρ (a.symm g) * U⁻¹) = _
    rw [map_mul,map_mul,map_inv,hres,mul_one,mul_inv_cancel]
  have hf' : η (Mixed.localFrob X b) = σ (Mixed.localFrob X b) := by
    change U * ρ (a.symm _) * U⁻¹ = _
    rw [hfσ,← af,a.symm_apply_apply,phi]
  have ht' : η (Mixed.localTame X b) = σ (Mixed.localTame X b) := by
    change U * ρ (a.symm _) * U⁻¹ = _
    rw [htσ,← atame,a.symm_apply_apply,tau]
  have heq := tame_equal hπ hi T.tame he hc hwe hk hf' ht'
  rw [← heq]
  exact ⟨V⟩

section
variable {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
  {M : Orientation K} {S : Finset (Place K)}

theorem regular_family_number (D : M.Presentations p) (hW : ∀ v h j, (D v h j).W.Normal)
    (hs : ContainsRequired p S) (b : NewProof.Local.Branch K Ω) (hb : (M.sites Ω).prime b ∉ S)
    (hπ : Irreducible π) (hi : IsAdic (principalAdicIdeal π)) (hw : 0 < w)
    (hd : w ≤ s-e) (hic : i ≠ c) (reg : Matrices (algebraMap ℤ_[p] R) π s e i c Q₀ t)
    (T : Mixed.PrimeData (M.sites Ω) b p (placeNorm ((M.sites Ω).prime b)))
    (σ : (M.sites Ω).decomp b →* GL n R) (hc : Continuous σ)
    (hr : Mixed.RegularSite (M.sites Ω) b T s hic (algebraMap ℤ_[p] R Q₀) t σ) :
    Nonempty (Family π w (AuxTame.depth (s + maxGap R (Fintype.card n)) w) (Fintype.card n ^ 2 - 1) σ) := by
  cases b with
  | infinite w j => exact (hb (hs.2 w)).elim
  | finite v j z =>
    have hv : ¬ Above p v := fun h => hb (hs.1 v h)
    let : CharZero (v.adicCompletion K) := Algebra.charZero_of_charZero K _
    let B := D v hv (origin v j)
    let : (Selmer.Primary.kernel B p).Normal :=
      Selmer.Primary.normal B (by unfold finInertia; infer_instance) (hW v hv _) p
    have u : NewProof.Local.Unramified (finInertia v) (M.φ v) := by
      simpa only [Orientation.frob,zpow_zero,mul_one] using M.unramified v j 0
    exact regular_family_from_source ((Selmer.Primary.tame B u p).shifted z) (M.finiteEquiv v j z)
      (M.continuous_finiteEquiv_symm v j z) rfl rfl hπ hi hw hd hic reg T σ hc hr


end

section
variable {K : Type} [Field K] {M : GlobalProof.FF.Frame K}

theorem regular_family_curve (b : GlobalProof.FF.Branch K)
    (hπ : Irreducible π) (hi : IsAdic (principalAdicIdeal π)) (hw : 0 < w)
    (hd : w ≤ s-e) (hic : i ≠ c) (reg : Matrices (algebraMap ℤ_[p] R) π s e i c Q₀ t)
    (T : Mixed.PrimeData M.sites b p (norm (M.sites.prime b)))
    (σ : M.sites.decomp b →* GL n R) (hc : Continuous σ)
    (hr : Mixed.RegularSite M.sites b T s hic (algebraMap ℤ_[p] R Q₀) t σ) :
    Nonempty (Family π w (AuxTame.depth (s + maxGap R (Fintype.card n)) w) (Fintype.card n ^ 2 - 1) σ) := by
  let : CompactSpace (D b.1) := decomposition_compact K b.1.w
  let B := M.tame b.1
  let : (Selmer.Primary.kernel B p).Normal :=
    Selmer.Primary.normal B (I_normal _) (M.wildNormal b.1) p
  exact regular_family_from_source (X := M.sites) (b := b) (H := D b.1) ((Selmer.Primary.tame B (M.degree b.1) p).shifted b.2)
    (MulEquiv.refl (D b.1)) (by exact continuous_id) rfl rfl hπ hi hw hd hic reg T σ hc hr

end

#print axioms regular_family_from_source
#print axioms regular_family_number
#print axioms regular_family_curve
end GlobalProof.FF.TameBounds
end
