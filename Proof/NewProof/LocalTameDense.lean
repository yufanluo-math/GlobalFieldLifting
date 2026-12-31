module

public import NewProof.LocalTameWords

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Open subgroups can be tested in finite quotients modulo P,
even if the subgroup does not contain P. No closedness of P is
required for these arguments. -/
noncomputable section
namespace NewProof.Local.TameWords

variable {G E J : Type} [Group G] [Group E] [Group J]

theorem equal_of_ker {f : G →* E} {A : G →* J} (h : f.ker ≤ A.ker)
    {x y : G} (he : f x = f y) : A x = A y := by
  apply div_eq_one.mp
  rw [← map_div]
  exact h (show x/y ∈ f.ker by rw [MonoidHom.mem_ker,map_div,div_eq_one]; exact he)

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {P H : Subgroup G} [P.Normal]
  {φ τ : G} {p q : ℕ}
local notation "π" => QuotientGroup.mk' P

theorem small_open (P : Subgroup G) [P.Normal] {S : Set G}
    (hS : IsOpen S) (h1 : 1 ∈ S) :
    ∃ N : Subgroup G, N.Normal ∧ IsOpen (N : Set G) ∧ P ≤ N ∧
      ∀ x ∈ N, ∃ y ∈ S, QuotientGroup.mk' P x = QuotientGroup.mk' P y := by
  obtain ⟨U,hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hS h1
  let V : Subgroup G := U
  have : V.Normal := inferInstanceAs (U : Subgroup G).Normal
  refine ⟨V ⊔ P,inferInstance,Subgroup.isOpen_mono le_sup_left U.toOpenSubgroup.isOpen,
    le_sup_right,?_⟩
  intro x hx
  obtain ⟨y,hy,z,hz,rfl⟩ := Subgroup.mem_sup_of_normal_right.mp hx
  refine ⟨y,hU hy,?_⟩
  rw [map_mul,show QuotientGroup.mk' P z = 1 from (QuotientGroup.eq_one_iff _).mpr hz,mul_one]

omit [CompactSpace G] [TotallyDisconnectedSpace G] in
theorem lc_quotient {N : Subgroup G} [N.Normal] (hn : IsOpen (N:Set G)) :
    IsLocallyConstant (QuotientGroup.mk' N) := by
  let : DiscreteTopology (G ⧸ N) := QuotientGroup.discreteTopology hn
  exact (IsLocallyConstant.iff_continuous _).mpr QuotientGroup.continuous_mk

theorem dense (u : PrimaryTame P φ τ p q) :
    Dense {x : G | ∃ m n : ℕ, π x = (π τ)^m * (π φ)^n} := by
  rw [dense_iff_inter_open]
  rintro S hS ⟨x,hx⟩
  obtain ⟨N,hN,ho,hp,hs⟩ := small_open P
    (hS.preimage (show Continuous (fun y : G => x*y) from continuous_const.mul continuous_id))
    (show x*1 ∈ S by rwa [mul_one])
  let : Finite (G ⧸ N) := N.quotient_finite_of_isOpen ho
  let A := QuotientGroup.mk' N
  have h : P ≤ A.ker := by rw [QuotientGroup.ker_mk']; exact hp
  obtain ⟨m,n,hm⟩ := cover u.dense A (lc_quotient ho) h (u.rel A h) x
  rw [← map_pow,← map_pow,← map_mul] at hm
  obtain ⟨y,hy,he⟩ := hs _ (QuotientGroup.eq.mp hm)
  refine ⟨x*y,hy,m,n,?_⟩
  rw [map_mul,← he,← map_mul,mul_inv_cancel_left,map_mul,map_pow,map_pow]

theorem periods (u : PrimaryTame P φ τ p q) (hH : IsOpen (H:Set G)) :
    ∃ a b : ℕ, 0 < a ∧ (π φ)^a ∈ H.map π ∧ (π τ)^(p^b) ∈ H.map π := by
  obtain ⟨N,hN,ho,hp,hs⟩ := small_open P hH H.one_mem
  let : Finite (G ⧸ N) := N.quotient_finite_of_isOpen ho
  let A := QuotientGroup.mk' N
  have h : P ≤ A.ker := by rw [QuotientGroup.ker_mk']; exact hp
  have mem (x : G) (hx : A x = 1) : π x ∈ H.map π := by
    obtain ⟨y,hy,he⟩ := hs x ((QuotientGroup.eq_one_iff _).mp hx)
    exact ⟨y,hy,he.symm⟩
  obtain ⟨b,hb⟩ := u.primary A (lc_quotient ho) h
  refine ⟨orderOf (A φ),b,orderOf_pos _,?_,?_⟩
  · rw [← map_pow]
    exact mem _ (by rw [map_pow,pow_orderOf_eq_one])
  · rw [← map_pow]
    exact mem _ (by rwa [map_pow])

theorem primary (u : PrimaryTame P φ τ p q) (hH : IsOpen (H:Set G)) {d : ℕ}
    {t : H} (ht : π t.val = (π τ)^d)
    (A : H →* E) (ha : IsLocallyConstant A) (hp : P.comap H.subtype ≤ A.ker) :
    ∃ b : ℕ, A t ^ (p^b) = 1 := by
  have hopen : IsOpen ((A.ker.map H.subtype : Subgroup G):Set G) :=
    hH.isOpenMap_subtype_val (A.ker : Set H) (ha.isOpen_fiber 1)
  obtain ⟨N,hN,ho,hn,hs⟩ := small_open P hopen (Subgroup.one_mem _)
  let : Finite (G ⧸ N) := N.quotient_finite_of_isOpen ho
  let B := QuotientGroup.mk' N
  have h : P ≤ B.ker := by rw [QuotientGroup.ker_mk']; exact hn
  have he : B t.val = (B τ)^d := by
    rw [← map_pow]
    apply equal_of_ker (f:=π) (by rw [QuotientGroup.ker_mk']; exact h)
    rwa [map_pow]
  obtain ⟨b,hb⟩ := u.primary B (lc_quotient ho) h
  have ht' : (t^(p^b):H).val ∈ N := by
    apply (QuotientGroup.eq_one_iff _).mp
    change B (t.val^(p^b)) = 1
    rw [map_pow,he,← pow_mul,Nat.mul_comm,pow_mul,hb,one_pow]
  obtain ⟨_,⟨y,hy,rfl⟩,he'⟩ := hs _ ht'
  have hker : ((π).comp H.subtype).ker ≤ A.ker := by
    intro g hg
    exact hp ((QuotientGroup.eq_one_iff g.val).mp hg)
  exact ⟨b,by rw [← map_pow]; exact (equal_of_ker hker (x:=t^(p^b)) (y:=y) he').trans hy⟩

end NewProof.Local.TameWords
