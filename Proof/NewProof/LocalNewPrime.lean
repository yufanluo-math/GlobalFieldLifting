module

public import NewProof.LocalSplit
public import NewProof.LocalQuadratic

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Complete local construction for the new dyadic determinant primes
with one residual eigenvalue and the ordinary cyclotomic DVR data. -/
noncomputable section
namespace NewProof.Local
open Matrix Graded IsDiscreteValuationRing IsLocalRing
variable {k R ι J : Type} [Field k] [CommRing R] [Fintype ι] [DecidableEq ι]
  [Fintype J] [DecidableEq J] {n : ℕ}

theorem upper_normalized (x : kˣ) (d : ℕ) :
    ∃ V : GL (Fin (d+1)) k, V.val * normalized x d * V⁻¹.val = upperJordan x.val d := by
  obtain ⟨V,hv⟩ := normalized_similar x d
  refine ⟨V,?_⟩
  rw [hv]
  ext i j
  simp [upperJordan,upperShift,diagonal_apply,Matrix.one_apply,eq_comm]

theorem normalized_split (A : GL ι k) (x : kˣ) (v : ι → k)
    (hv : v ≠ 0) (he : A.val *ᵥ v = x.val • v) :
    ∃ (d n : ℕ) (e : Fin (d+1) ⊕ Fin n ≃ ι) (C : GL ι k) (B : GL (Fin n) k),
      A.val = C.val * reindex e e (fromBlocks (normalized x d) 0 0 B.val) * C⁻¹.val := by
  obtain ⟨d,n,σ,L,B,h⟩ := jordan_split A x v hv he
  obtain ⟨V,hv⟩ := upper_normalized x d
  let W : GL (Fin (d+1) ⊕ Fin n) k :=
    ⟨fromBlocks V.val 0 0 1,fromBlocks V⁻¹.val 0 0 1,
     by simp [fromBlocks_multiply],
     by simp [fromBlocks_multiply]⟩
  let J := fromBlocks (normalized x d) 0 0 B.val
  have hw : W.val * J * W⁻¹.val = fromBlocks (upperJordan x.val d) 0 0 B.val := by
    change fromBlocks V.val 0 0 1 * J * fromBlocks V⁻¹.val 0 0 1 = _
    simp [J,fromBlocks_multiply]
    simpa using hv
  let C := L * W
  have hC : reindex σ σ A.val = C.val * J * C⁻¹.val := by
    have h' := congrArg (fun Z => Z * L⁻¹.val) h
    change reindex σ σ A.val * L.val * L⁻¹.val = _ at h'
    rw [mul_assoc,show L.val*L⁻¹.val = 1 from L.val_inv,mul_one] at h'
    dsimp only [C]
    rw [h',← hw,_root_.mul_inv_rev,Units.val_mul,Units.val_mul]
    simp only [mul_assoc]
  let r := reindexRingEquiv k σ.symm
  let U := Units.map r.toRingHom.toMonoidHom C
  refine ⟨d,n,σ.symm,U,B,?_⟩
  have hr := congrArg r hC
  have hi : r (reindex σ σ A.val) = A.val := by
    change (reindexRingEquiv k σ).symm (reindexRingEquiv k σ A.val) = A.val
    exact RingEquiv.symm_apply_apply _ _
  rw [hi,map_mul,map_mul] at hr
  exact hr

variable [IsDomain R] [IsDiscreteValuationRing R] {ξ : Rˣ} {e : ℕ}

theorem pair_of_eigenvalue (t : (ResidueField R)ˣ →* Rˣ)
    (ht : ∀ x, residue R (t x).val = x.val) (hξ : Irreducible (ξ.val-1))
    (h2 : addVal R 2 = e) (he : Fintype.card ι < e)
    (A : GL ι (ResidueField R)) (x : (ResidueField R)ˣ) (v : ι → ResidueField R)
    (hv : v ≠ 0) (heig : A.val *ᵥ v = x.val • v) :
    ∃ F T : GL ι R, GeneralLinearGroup.map (residue R) F = A ∧
      GeneralLinearGroup.det F = t (GeneralLinearGroup.det A) ∧
      GeneralLinearGroup.map (residue R) T = 1 ∧ T*T = 1 ∧ GeneralLinearGroup.det T = -1 ∧
      Commute F T := by
  obtain ⟨d,n,σ,C,B,hA⟩ := normalized_split A x v hv heig
  have hsize := Fintype.card_congr σ
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin] at hsize
  exact frobenius_pair t ht hξ h2 (by omega) x B σ C A hA

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace R] [IsTopologicalRing R] [IsAdicComplete (maximalIdeal R) R]
  [∀ m, Finite (trunc (maximalIdeal R) m)] {H : Subgroup G} {φ : G} {χ : G →* Rˣ}

/-- The new-prime case of §4. The input Frobenius is the actual original
matrix. The adic representations are continuous in the ring topology. -/
theorem new_dyadic_prime (u : Unramified H φ) (hi : IsAdic (maximalIdeal R))
    (t : (ResidueField R)ˣ →* Rˣ) (ht : ∀ x, residue R (t x).val = x.val)
    (hξ : Irreducible (ξ.val-1)) (h2 : addVal R 2 = e) (he : Fintype.card ι < e)
    {A : G →* GL ι (ResidueField R)} (hl : IsLocallyConstant A) (hu : H ≤ A.ker)
    (x : (ResidueField R)ˣ) (v : ι → ResidueField R)
    (hv : v ≠ 0) (heig : (A φ).val *ᵥ v = x.val • v)
    (hsgn : ∀ g, χ g = 1 ∨ χ g = -1) (hχ : IsLocallyConstant χ) :
    ∃ σ : G →* GL ι R, Continuous σ ∧ ∀ g,
      GeneralLinearGroup.map (residue R) (σ g) = A g ∧
      GeneralLinearGroup.det (σ g) = t (GeneralLinearGroup.det (A g)) * χ g := by
  obtain ⟨F,T,hF,hd,hr,ht',hd',hc⟩ := pair_of_eigenvalue t ht hξ h2 he (A φ) x v hv heig
  have hne : (-1:Rˣ) ≠ 1 := by
    intro h
    have he' : (-1:R) = 1 := congrArg Units.val h
    have hz : (2:R) = 0 := by
      rw [← one_add_one_eq_two]
      exact (congrArg (fun a : R => a + 1) he'.symm).trans (neg_add_cancel _)
    rw [hz,addVal_zero] at h2
    exact ENat.top_ne_natCast e h2
  exact u.quadratic hi t hl hu hne hsgn hχ hF hd hr ht' hd' hc

end NewProof.Local
