module
public import Mathlib.Topology.Algebra.Group.Subgroup

public import NewProof.LocalTamePeriods

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Explicit generators for an arbitrary open subgroup modulo its
intersection with P, including the powers and the translated
Frobenius that occur in the universal finite lifting problem. -/
noncomputable section
namespace NewProof.Local.TameWords

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {P H : Subgroup G} [P.Normal] {φ τ : G} {p q : ℕ}

structure Generators (P H : Subgroup G) [P.Normal] (φ τ : G) (p : ℕ) where
  f : H
  t : H
  a : ℕ
  b : ℤ
  d : ℕ
  k : ℕ
  apos : 0 < a
  dpos : 0 < d
  dvd : d ∣ p^k
  frob : QuotientGroup.mk' P f.val = (QuotientGroup.mk' P τ)^b * (QuotientGroup.mk' P φ)^a
  tame : QuotientGroup.mk' P t.val = (QuotientGroup.mk' P τ)^d
  gen : (Subgroup.closure (insert f (insert t ((P.comap H.subtype):Set H)))).topologicalClosure = ⊤

local notation "π" => QuotientGroup.mk' P

theorem Generators.rel (g : Generators P H φ τ p) (u : PrimaryTame P φ τ p q) :
    g.f * g.t * g.f⁻¹ / g.t^(q^g.a) ∈ P.comap H.subtype := by
  have h := u.rel π (by rw [QuotientGroup.ker_mk'])
  apply (QuotientGroup.eq_one_iff (g.f.val * g.t.val * g.f.val⁻¹ / g.t.val^(q^g.a))).mp
  change π (g.f.val * g.t.val * g.f.val⁻¹ / g.t.val^(q^g.a)) = 1
  rw [map_div,map_mul,map_mul,map_inv,map_pow,g.frob,g.tame,div_eq_one]
  exact shifted_relation h _ _ _

theorem Generators.map {E : Type} [Group E] (g : Generators P H φ τ p)
    (A : G →* E) (ha : P ≤ A.ker) :
    A g.f.val = (A τ)^g.b * (A φ)^g.a ∧ A g.t.val = (A τ)^g.d := by
  have h : (π).ker ≤ A.ker := by rw [QuotientGroup.ker_mk']; exact ha
  constructor
  · rw [← map_zpow,← map_pow,← map_mul]
    exact equal_of_ker h (by rw [map_mul,map_zpow,map_pow,g.frob])
  · rw [← map_pow]
    exact equal_of_ker h (by rw [map_pow,g.tame])

variable [CompactSpace G] [TotallyDisconnectedSpace G] [Fact p.Prime]

theorem generators (u : PrimaryTame P φ τ p q) (hH : IsOpen (H:Set G)) :
    Nonempty (Generators P H φ τ p) := by
  obtain ⟨r,k,hr,hf,ht⟩ := periods u hH
  have h := u.rel π (by rw [QuotientGroup.ker_mk'])
  obtain ⟨d,hd,hdk,⟨t,ht,he⟩,hd'⟩ :=
    inertia_period (pow_pos (Fact.out : p.Prime).pos k) ht
  obtain ⟨a,b,ha,⟨f,hf,he'⟩,ha'⟩ := frobenius_period h hr hf
  let F : H := ⟨f,hf⟩
  let T : H := ⟨t,ht⟩
  refine ⟨⟨F,T,a,b,d,k,ha,hd,hdk,he',he,?_⟩⟩
  let L := Subgroup.closure (insert F (insert T ((P.comap H.subtype):Set H)))
  have hF : F ∈ L := Subgroup.subset_closure (Set.mem_insert _ _)
  have hT : T ∈ L := Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hL : Dense (L : Set H) := by
    apply ((dense u).preimage hH.isOpenMap_subtype_val).mono
    rintro x ⟨m,n,hx⟩
    have hx' : (π τ)^m * (π φ)^n ∈ H.map π := ⟨x.val,x.property,hx⟩
    obtain ⟨z,hz,hz'⟩ := ha' m n hx'
    obtain ⟨l,hl⟩ := hd' z hz
    let y := T^l * F^(n/a)
    have hy : y ∈ L := L.mul_mem (L.zpow_mem hT _) (L.pow_mem hF _)
    have heq : π x.val = π y.val := by
      change π x.val = π (t^l * f^(n/a))
      rw [map_mul,map_pow,map_zpow,he,he',← hl,hx,hz']
    have hxy : x/y ∈ P.comap H.subtype :=
      (QuotientGroup.eq_one_iff (x.val/y.val)).mp
        (show π (x.val/y.val) = 1 by rw [map_div,div_eq_one,heq])
    have hxL : x/y ∈ L := Subgroup.subset_closure
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hxy))
    exact (div_mul_cancel x y) ▸ L.mul_mem hxL hy
  exact SetLike.coe_injective hL.closure_eq

end NewProof.Local.TameWords
