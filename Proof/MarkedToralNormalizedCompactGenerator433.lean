module

public import MarkedToralNormalizedCyclicLift433
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Compactness.Compact

@[expose] public section


/-! A directed system of surjective finite cyclic coordinates on a compact
group admits a single simultaneous generator with its value prescribed
at one level. The powers of the generator match every other element at
all levels after taking closure in the original compact group. -/
noncomputable section
namespace LiftingAudit.MarkedToralNativeInertia
set_option Elab.async false
set_option maxHeartbeats 1200000
variable {G J : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
  (D : J → Type*) [∀ j, Group (D j)] [∀ j, Finite (D j)] [∀ j, IsCyclic (D j)]
  (r : ∀j, G →* D j) (c : ∀j, IsLocallyConstant (r j))
  (sur : ∀j, Function.Surjective (r j))
  (direct : ∀ i j, ∃ k, (r k).ker ≤ (r i).ker ∧ (r k).ker ≤ (r j).ker)

include sur c direct in
theorem normalizedCompactGenerator (j₀ : J) (z : D j₀) (hz : ∀ x, ∃ n : ℕ, z^n=x) :
    ∃ τ : G, r j₀ τ=z ∧ ∀ y : G, ∃ x : G, x∈closure (Set.range (fun n : ℤ => τ^n)) ∧ ∀ j, r j x=r j y := by
  let gen j (v : D j) := ∀ y : D j, ∃ n : ℕ, v^n=y
  let C (j : J) : Set G := {x | gen j (r j x) ∧ r j₀ x=z}
  have surFactor {i k} (h : (r k).ker ≤ (r i).ker) : ∃ f : D k →* D i, Function.Surjective f ∧
      ∀ x, f (r k x)=r i x := by
    let f := (r k).liftOfSurjective (sur k) ⟨r i,h⟩
    have eq : f.comp (r k)=r i := MonoidHom.liftOfRightInverse_comp _ _ _ _
    refine ⟨f,?_,DFunLike.congr_fun eq⟩
    intro y
    obtain ⟨x,hx⟩ := sur i y
    exact ⟨r k x,(DFunLike.congr_fun eq x).trans hx⟩
  have inherit {i k} (h : (r k).ker ≤ (r i).ker) {x : G} (hg : gen k (r k x)) : gen i (r i x) := by
    obtain ⟨f,hf,he⟩ := surFactor h
    intro y
    obtain ⟨v,rfl⟩ := hf y
    obtain ⟨n,hn⟩ := hg v
    exact ⟨n,(congrArg (fun t => t^n) (he x).symm).trans ((map_pow f _ _).symm.trans (congrArg f hn))⟩
  have cC (j : J) : IsClosed (C j) := by
    have closed : IsClosed ((r j) ⁻¹' {v | gen j v}) := by
      rw [← isOpen_compl_iff]
      exact c j {v | gen j v}ᶜ
    exact closed.inter ((c j₀).isClopen_fiber z).isClosed
  have neC (j : J) : (C j).Nonempty := by
    obtain ⟨k,hi,h₀⟩ := direct j j₀
    obtain ⟨f,hf,he⟩ := surFactor h₀
    obtain ⟨v,hv,gv⟩ := lift_generator f hf z hz
    obtain ⟨x,rfl⟩ := sur k v
    exact ⟨x,inherit hi gv,(he x).symm.trans hv⟩
  have dC : Directed (· ⊇ ·) C := by
    intro i j
    obtain ⟨k,hi,hj⟩ := direct i j
    exact ⟨k,fun _ hx => ⟨inherit hi hx.1,hx.2⟩,fun _ hx => ⟨inherit hj hx.1,hx.2⟩⟩
  have : Nonempty J := ⟨j₀⟩
  obtain ⟨τ,hτ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed C dC neC
    (fun j => (cC j).isCompact) cC
  have hτj := Set.mem_iInter.mp hτ
  refine ⟨τ,(hτj j₀).2,?_⟩
  intro y
  let B (j : J) : Set G := closure (Set.range (fun n : ℤ => τ^n)) ∩ {x | r j x=r j y}
  have cB j : IsClosed (B j) := isClosed_closure.inter ((c j).isClopen_fiber _).isClosed
  have neB j : (B j).Nonempty := by
    obtain ⟨n,hn⟩ := (hτj j).1 (r j y)
    refine ⟨τ^(n : ℤ),subset_closure (Set.mem_range_self _),?_⟩
    change r j (τ^(n : ℤ)) = r j y
    rw [zpow_natCast,map_pow,hn]
  have monotone {i k} (hik : (r k).ker ≤ (r i).ker) : B k⊆B i := by
    obtain ⟨f,_,he⟩ := surFactor hik
    intro x hx
    exact ⟨hx.1,(he x).symm.trans ((congrArg f hx.2).trans (he y))⟩
  have dB : Directed (· ⊇ ·) B := by
    intro i j
    obtain ⟨k,hi,hj⟩ := direct i j
    exact ⟨k,monotone hi,monotone hj⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed B dB neB
    (fun j => (cB j).isCompact) cB
  exact ⟨x,(Set.mem_iInter.mp hx j₀).1,fun j => (Set.mem_iInter.mp hx j).2⟩

#print axioms normalizedCompactGenerator
end LiftingAudit.MarkedToralNativeInertia
