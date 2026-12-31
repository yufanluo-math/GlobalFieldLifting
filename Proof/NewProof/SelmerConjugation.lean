module

public import NewProof.LocalFamily

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Changes of integral frame for the local families

An arbitrary invertible matrix acts on the entire family, its
lattice and all correction formulas. This is used both at the
initial places and at primes selected by simultaneous detection.
-/
noncomputable section
namespace NewProof.Local
open Matrix LiftingAudit

variable {R S n G : Type} [CommRing R] [CommRing S] [Group G]
  [Fintype n] [DecidableEq n]

namespace Frame
variable (g : GL n R)

def act : Matrix n n R ≃ₗ[R] Matrix n n R where
  toFun X := g.val * X * g⁻¹.val
  invFun X := g⁻¹.val * X * g.val
  map_add' X Y := by rw [mul_add,add_mul]
  map_smul' a X := by rw [Matrix.mul_smul,Matrix.smul_mul]; rfl
  left_inv X := by
    simp only [Matrix.mul_assoc]
    rw [Units.inv_mul,Matrix.mul_one,← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul]
  right_inv X := by
    simp only [Matrix.mul_assoc]
    rw [Units.mul_inv,Matrix.mul_one,← Matrix.mul_assoc,Units.mul_inv,Matrix.one_mul]

lemma act_one : act g 1 = 1 := by
  change g.val * 1 * g⁻¹.val = 1
  rw [Matrix.mul_one,Units.mul_inv]

lemma act_mul (X Y : Matrix n n R) : act g (X*Y) = act g X * act g Y := by
  change g.val * (X*Y) * g⁻¹.val = (g.val * X * g⁻¹.val) * (g.val * Y * g⁻¹.val)
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc g⁻¹.val g.val,Units.inv_mul,Matrix.one_mul]

lemma act_trace (X : Matrix n n R) : (act g X).trace = X.trace := by
  change (g.val * X * g⁻¹.val).trace = _
  rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,Units.inv_mul,Matrix.one_mul]

lemma act_map (f : R →+* S) (X : Matrix n n R) :
    f.mapMatrix (act g X) = act (GeneralLinearGroup.map f g) (f.mapMatrix X) := by
  change f.mapMatrix (g.val * X * g⁻¹.val) =
    f.mapMatrix g.val * f.mapMatrix X * (GeneralLinearGroup.map f g)⁻¹.val
  rw [map_mul,map_mul,← map_inv]
  rfl

abbrev representation (σ : G →* GL n R) : G →* GL n R :=
  (MulAut.conj g).toMonoidHom.comp σ

lemma val_apply (σ : G →* GL n R) (x : G) :
    (representation g σ x).val = act g (σ x).val := rfl

lemma val_inv (σ : G →* GL n R) (x : G) :
    (representation g σ x)⁻¹.val = act g (σ x)⁻¹.val := by
  rw [← map_inv,val_apply,map_inv]

def cochains : Cochain G n R ≃ₗ[R] Cochain G n R where
  toFun z x := act g (z x)
  invFun z x := (act g).symm (z x)
  map_add' _ _ := funext fun _ => map_add (act g) _ _
  map_smul' _ _ := funext fun _ => map_smul (act g) _ _
  left_inv _ := funext fun _ => (act g).symm_apply_apply _
  right_inv _ := funext fun _ => (act g).apply_symm_apply _

lemma cobound (σ : G →* GL n R) (B : Matrix n n R) :
    cochains g (matrixCobound σ B) = matrixCobound (representation g σ) (act g B) := by
  funext x
  change act g (B - (σ x).val * B * (σ x)⁻¹.val) =
    act g B - (representation g σ x).val * act g B * (representation g σ x)⁻¹.val
  rw [map_sub,act_mul,act_mul,val_apply,val_inv]

lemma correct {π : R} {a r : ℕ} {σ τ : G →* GL n R} {z : Cochain G n R}
    (h : Corrects π a r z σ τ) :
    Corrects π a r (cochains g z) (representation g σ) (representation g τ) := by
  intro x
  rw [val_apply,val_inv,← act_mul,act_map,h x,← act_map,map_add,act_one,map_smul]
  rfl

variable {π : R} {r d t : ℕ} {σ : G →* GL n R}

omit [Group G] in
lemma image (π : R) (r : ℕ) (Z : Submodule R (Cochain G n R)) :
    modCochain π r '' ((Z.map (cochains g).toLinearMap) : Set (Cochain G n R)) =
    cochains (GeneralLinearGroup.map (principalAdicMk π r) g) '' (modCochain π r '' (Z : Set _)) := by
  ext y
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨_,⟨z,hz,rfl⟩,funext fun x => (act_map g (principalAdicMk π r) (z x)).symm⟩
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨_,⟨z,hz,rfl⟩,funext fun x => act_map g (principalAdicMk π r) (z x)⟩

end Frame

variable [TopologicalSpace R] [IsTopologicalRing R] [TopologicalSpace G]
  {π : R} {w d t : ℕ} {σ : G →* GL n R}

open NewProof.Local.Frame

def Lattice.conjugate (Z : Lattice π t σ) (g : GL n R) :
    Lattice π t (representation g σ) where
  Z := Z.Z.map (cochains g).toLinearMap
  finite := by
    have := Z.finite
    exact Module.Finite.of_surjective _
      (Submodule.equivMapOfInjective _ (cochains g).injective Z.Z).surjective
  free := by
    have := Z.free
    exact Module.Free.of_equiv (Submodule.equivMapOfInjective _ (cochains g).injective Z.Z)
  rank := (Submodule.equivMapOfInjective _ (cochains g).injective Z.Z).finrank_eq.symm.trans Z.rank
  continuous := by
    rintro _ ⟨z,hz,rfl⟩
    change Continuous (fun x => g.val * z x * g⁻¹.val)
    exact (continuous_const.matrix_mul (Z.continuous z hz)).matrix_mul continuous_const
  trace := by
    rintro _ ⟨z,hz,rfl⟩ x
    exact (act_trace g (z x)).trans (Z.trace z hz x)
  cocycle := by
    rintro _ ⟨z,hz,rfl⟩ x y
    change act g (z (x*y)) = act g (z x) + (representation g σ x).val *
      act g (z y) * (representation g σ x)⁻¹.val
    rw [Z.cocycle z hz,map_add,act_mul,act_mul,val_apply,val_inv]
  saturated := by
    intro z h
    obtain ⟨y,rfl⟩ := (cochains g).surjective z
    obtain ⟨w,hw,eq⟩ := h
    have e : w = π • y := (cochains g).injective (eq.trans (map_smul (cochains g) π y).symm)
    exact ⟨y,Z.saturated y (e ▸ hw),rfl⟩
  cobound := by
    intro B
    obtain ⟨X,rfl⟩ := (act g).surjective B
    exact ⟨_,Z.cobound X,NewProof.Local.Frame.cobound g σ X⟩

def Family.conjugate (F : Family π w d t σ) (g : GL n R) :
    Family π w d t ((MulAut.conj g).toMonoidHom.comp σ) where
  deep := F.deep
  members := representation g '' F.members
  center := ⟨σ,F.center,rfl⟩
  continuous := by
    rintro _ ⟨ρ,hρ,rfl⟩
    change Continuous (fun x => g * ρ x * g⁻¹)
    exact (continuous_const.mul (F.continuous ρ hρ)).mul continuous_const
  det := by
    rintro _ ⟨ρ,hρ,rfl⟩ x
    change GeneralLinearGroup.det (g * ρ x * g⁻¹) = GeneralLinearGroup.det (g * σ x * g⁻¹)
    rw [map_mul,map_mul,map_mul,map_mul,F.det ρ hρ]
  congr := by
    rintro _ ⟨ρ,hρ,rfl⟩ x
    change GeneralLinearGroup.map _ (g * ρ x * g⁻¹) =
      GeneralLinearGroup.map (principalAdicMk π w) (g * σ x * g⁻¹)
    rw [map_mul,map_mul,map_mul,map_mul,F.congr ρ hρ]
  lattice := F.lattice.conjugate g
  constant := by
    rintro _ ⟨ρ,hρ,rfl⟩
    obtain ⟨Z,hZ⟩ := F.constant ρ hρ
    refine ⟨Z.conjugate g,?_⟩
    intro r hr
    exact (image g π r Z.Z).trans
      ((congrArg (Set.image (cochains (GeneralLinearGroup.map (principalAdicMk π r) g)))
        (hZ r hr)).trans (image g π r F.lattice.Z).symm)
  correct := by
    rintro _ ⟨ρ,hρ,rfl⟩ a ha r hr _ ⟨z,hz,rfl⟩
    obtain ⟨τ,hτ,h⟩ := F.correct ρ hρ a ha r hr z hz
    exact ⟨_,⟨τ,hτ,rfl⟩,NewProof.Local.Frame.correct g h⟩

#print axioms Lattice.conjugate
#print axioms Family.conjugate
end NewProof.Local
