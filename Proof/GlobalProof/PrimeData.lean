module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import GlobalProof.Conjugation
public import GlobalProof.Frob
public import NewProof.MovingNumberBrauer
public import NewProof.MovingNumberData
public import NewProof.SelmerPrimaryTame
public import NewProof.SelmerPrimaryPrime

@[expose] public section


/-!
# Input for moving ramification on the full arithmetic group

The tame data use the norm of a point on the complete curve. Arithmetic
Frobenius can be changed by any integral power of the oriented generator.
-/
noncomputable section
namespace GlobalProof.FF.Frame
open NewProof NewProof.Local NewProof.Moving.Number
set_option maxHeartbeats 720000
variable {K : Type} [Field K] (M : Frame K) {p : ℕ} [Fact p.Prime]
    (c : Cross K p) (T : Transitive K)
local notation "Γ" => Gal(AlgebraicClosure K/K)

theorem shifted (a : Point K) (z : ℤ) : Local.Unramified (I a) (M.shiftFrob a z) := by
  have hz := (I a).zpow_mem (M.mem a) z
  constructor
  · let H := Subgroup.closure (insert (M.shiftFrob a z) (I a : Set (D a)))
    have incl : I a ≤ H := fun x hx => Subgroup.subset_closure (Set.mem_insert_of_mem _ hx)
    have hf : M.φ a ∈ H := by
      have h : M.φ a * M.τ a ^ z ∈ H :=
        Subgroup.subset_closure (Set.mem_insert (M.shiftFrob a z) _)
      simpa only [mul_inv_cancel_right] using H.mul_mem h (H.inv_mem (incl hz))
    apply top_unique
    rw [← (M.degree a).dense]
    apply Subgroup.topologicalClosure_mono
    rw [Subgroup.closure_le]
    rintro _ (rfl|hx)
    · exact hf
    exact incl hx
  · intro m hm
    obtain ⟨ν,hν,hi,hf⟩ := (M.degree a).degree m hm
    refine ⟨ν,hν,hi,?_⟩
    rw [shiftFrob,map_mul,show ν (M.τ a ^ z) = 1 from hi hz,mul_one,hf]

def primeData (b : Branch K) (c : Cross K p) :
    Mixed.PrimeData M.sites b p (norm (M.sites.prime b)) where
  coprime := M.coprime _ c.pos c.ne
  tame := (M.tame b.1).shifted (M.degree b.1) b.2
  wild := fun x hx => ⟨x,(M.tame b.1).wild hx,rfl⟩

theorem free (b : Branch K) : Inertia.UnramifiedFree M.sites b :=
  transportFree (H := ↥(D b.1)) (I := I b.1) (φ := M.shiftFrob b.1 b.2) M.sites b (MulEquiv.refl (D b.1)) continuous_id continuous_id
    (imageI_iff b.1) rfl (M.shifted b.1 b.2)

include c T in
theorem inertia_facts (S : Finset (FinPrime K)) : Moving.InertiaFacts M.sites p S := by
  refine ⟨M.inertia_conj T,?_⟩
  intro b _ H _ f hf hm k hk ht
  have mem (a : D b.1) (ha : a ∈ I b.1) : a.val ∈ M.sites.inertia b := ⟨a,ha,rfl⟩
  have gen := (M.tame b.1).p_generator (M.coprime _ c.pos c.ne) (f ∘ (D b.1).subtype)
    (hf.comp_continuous continuous_subtype_val)
    (fun a ha y hy => hm _ (mem a ha) _ (mem y hy)) k (fun a ha => hk _ (mem a ha)) ht
  rintro _ ⟨a,ha,rfl⟩
  exact gen a ha

include c in
theorem tame_relation (b : Branch K) :
    Moving.TameRelation M.sites p b (norm (M.sites.prime b)) := by
  intro H _ _ hH f hf
  exact (M.tame b.1).relation_in_p_group (M.coprime _ c.pos c.ne) hH f hf b.2

theorem frob_splits {H : Type} [Group H] {A : Γ →* H} (lc : IsLocallyConstant A)
    (b : Branch K) (hu : ∀ g ∈ M.sites.inertia b, A g = 1)
    (hf : A (M.sites.φ b) = 1) : M.sites.Split A.ker b := by
  have h := (M.shifted b.1 b.2).unique (A.comp (D b.1).subtype) 1
    (lc.comp_continuous continuous_subtype_val) IsLocallyConstant.one
    (fun x hx => hu _ ⟨x,hx,rfl⟩) (fun _ _ => rfl) hf
  exact fun g hg => DFunLike.congr_fun h (⟨g,hg⟩ : D b.1)

theorem allAway (S : Finset (FinPrime K)) : Away M.sites S where
  compact b _ := decomposition_compact K b.1.w
  free b _ := M.free b
  normal b _ := by
    intro x hx y
    have hx' := (imageI_iff b.1 x).mp hx
    apply (imageI_iff b.1 _).mpr
    have aux {G : Type} [Group G] (H : Subgroup G) (h : H.Normal)
        (u : G) (hu : u ∈ H) (v : G) : v⁻¹*u*v ∈ H := by
      simpa only [inv_inv] using h.conj_mem u hu v⁻¹
    exact aux _ (I_normal b.1) _ hx' y

#print axioms primeData
#print axioms allAway
#print axioms inertia_facts
end GlobalProof.FF.Frame
end
