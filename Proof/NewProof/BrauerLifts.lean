module

public import NewProof.BrauerLocal

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Local solutions of the pulled-back central extension. -/
noncomputable section
namespace NewProof.Moving
variable {G P B Γ : Type} [Group G] [TopologicalSpace G]
  [Group Γ] [Fintype Γ] [LinearOrder Γ] {m p : ℕ} [NeZero m]
  {X : Sites G P B} {χ : Γ →* (ZMod m)ˣ} {σ : G →* Γ}
  {b : Form Γ (ZMod m)} {d : G → Row Γ (ZMod m)}
set_option linter.unusedSectionVars false

/-- Over a subgroup on which the original cocycle is a coboundary,
lift its conjugating element to the central extension. -/
theorem at_coboundary (hb : Compatible χ b) (hs : IsLocallyConstant (σ : G → Γ))
    (r : B) (w : Row Γ (ZMod m))
    (hw : ∀ g ∈ X.decomp r, d g = reg (σ g) w - w) :
    LocalSplit X (χ.comp σ) (centralDefect χ b σ d) r := by
  let e : Central b := ⟨w,0⟩
  let a : X.decomp r → Central b := fun u => e⁻¹ * hb.action (σ u) e
  have ax (u : X.decomp r) : (a u).x = d u := by
    change -w + reg (σ u) w = _
    rw [hw _ u.property, sub_eq_add_neg,add_comm]
  have am (u v : X.decomp r) : a (u*v) = a u * hb.action (σ u) (a v) := by
    unfold a
    rw [Subgroup.coe_mul,map_mul,map_mul,MulAut.mul_apply,map_mul (hb.action _), map_inv]
    simp only [mul_assoc,mul_inv_cancel_left]
  refine ⟨fun u => (a u).z, ?_, ?_⟩
  · exact (hs.comp_continuous (continuous_subtype_val :
      Continuous (Subtype.val : X.decomp r → G))).comp (fun t => (e⁻¹ * hb.action t e).z)
  · intro u v
    dsimp only
    rw [am,Central.z_mul]
    change (a u).z + ((χ (σ u) : ZMod m) * (a v).z + correction χ b (σ u) (a v).x) +
      b (a u).x (reg (σ u) (a v).x) = _
    rw [ax, ax, centralDefect, MonoidHom.comp_apply]
    abel

/-- At the old temporary prime the prescribed local cocycle is supported
on the identity line. The strictly upper triangular factor set vanishes
on that line, including in residue characteristic two. -/
theorem at_identity_line (hb : Compatible χ b) (r : B)
    (spl : X.Split σ.ker r)
    (line : ∀ g ∈ X.decomp r, ∃ a : ZMod m, d g = a • atom 1) :
    LocalSplit X (χ.comp σ) (centralDefect χ b σ d) r := by
  refine ⟨fun _ => 0, IsLocallyConstant.const _, ?_⟩
  intro u v
  have h : σ u = 1 := spl u.property
  obtain ⟨z,hz⟩ := line _ u.property
  obtain ⟨z',hz'⟩ := line _ v.property
  rw [centralDefect,h,correction_one hb,reg_one,hz,hz']
  simp only [mul_zero, zero_add, map_smul, LinearMap.smul_apply, hb.diagonal, smul_zero]

theorem central_is_pgroup (b : Form Γ (ZMod m)) (k : ℕ) (hm : m = p^k) :
    IsPGroup p (Central b) := by
  apply IsPGroup.of_card (n := k*Nat.card Γ + k)
  rw [Central.card, Row, Nat.card_fun, Nat.card_zmod,hm,pow_add,pow_mul]

/-- A local primitive for the scalar two-cocycle over a split subgroup
gives a literal homomorphism to the finite central extension. -/
theorem split_gives_hom (hb : Compatible χ b) (hd : Crossed σ d) (r : B)
    (spl : X.Split σ.ker r)
    (lift : LocalSplit X (χ.comp σ) (centralDefect χ b σ d) r) :
    ∃ f : X.decomp r →* Central b, IsLocallyConstant (f : X.decomp r → Central b) ∧
      ∀ u : X.decomp r, (f u).x = d u := by
  obtain ⟨z,lc,hz⟩ := lift
  let f : X.decomp r → Central b := fun u => ⟨d u,z u⟩
  have mul (u v : X.decomp r) : f (u*v) = f u * f v := by
    have h : σ u = 1 := spl u.property
    apply Central.ext
    · change d ((u : G) * v) = d u + d v
      rw [hd.add,h,reg_one]
    · change z (u*v) = z u + z v + b (d u) (d v)
      rw [hz,MonoidHom.comp_apply,centralDefect,h,map_one,Units.val_one,one_mul,reg_one,
        correction_one hb,zero_add]
  have one : f 1 = 1 := mul_left_cancel ((mul 1 1).symm.trans (by rw [one_mul,mul_one]))
  let F : X.decomp r →* Central b := ⟨⟨f,one⟩,mul⟩
  exact ⟨F,lc_pair (hd.lc.comp_continuous continuous_subtype_val) lc
    (fun x t => (⟨x,t⟩ : Central b)),fun _ => rfl⟩

/-- The local lift at the last prime implies the norm test. -/
theorem last_vanishes (ℓ : Row Γ (ZMod m) →ₗ[ZMod m] ZMod m) (h : ℓ (atom 1) = 0)
    (hn : ∀ x, ℓ (x + dagger χ x) = 0)
    (hd : Crossed σ d) (r : B) (spl : X.Split σ.ker r) (hin : d (X.τ r) = atom 1)
    (k : ℕ) (hm : m = p ^ k) (q : ℕ) (hq : ∃ a, q = 1 + m*a)
    (tame : TameRelation X p r q)
    (lift : LocalSplit X (χ.comp σ) (centralDefect χ (upper (beta χ ℓ)) σ d) r) :
    ℓ (d (X.φ r)) = 0 := by
  obtain ⟨f,hf,hx⟩ := split_gives_hom (compatible_beta χ ℓ h hn) hd r spl lift
  let t : X.decomp r := ⟨X.τ r,X.ile r (X.τmem r)⟩
  let s : X.decomp r := ⟨X.φ r,X.φmem r⟩
  have ht : (f t).x = atom 1 := (hx t).trans hin
  have comm := Central.tame_forces_commuting (beta χ ℓ) (f s) (f t) 1 ht q hq
    (tame _ (central_is_pgroup _ k hm) f hf)
  have z := (Central.commutes_iff (f t) (f s)).mp comm.symm
  rw [beta_commutator χ ℓ h hn,ht,beta_at_identity,hx] at z
  exact z

#print axioms at_coboundary
#print axioms at_identity_line
#print axioms last_vanishes
end NewProof.Moving
end
