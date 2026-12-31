module

public import Unconditional.BrauerInflateRight
public import Unconditional.BrauerCyclicReduce

@[expose] public section


/-! A splitting over the kernel and Hilbert 90 reduce a factor set to
a cyclic algebra. All cochains remain locally constant. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open NewProof.Temporary.PT NewProof.Moving.Number
set_option maxRecDepth 6800
set_option maxHeartbeats 770000
set_option Elab.async false
variable {G A Q : Type} [Group G] [CommGroup A] [MulDistribMulAction G A] [Group Q]
  [TopologicalSpace G] [IsTopologicalGroup G]

def HasH90 (ν : G →* Q) (A : Type) [CommGroup A] [MulDistribMulAction G A] : Prop :=
  ∀ c : ν.ker → A, IsLocallyConstant c →
    (∀ g h : ν.ker, c (g*h) = c g * (g.val • c h)) →
    ∃ b : A, ∀ g : ν.ker, c g = (g.val • b) / b

theorem factor_lc (act : ∀ x : A, IsLocallyConstant (fun g : G => g • x))
    {d : G → A} (ld : IsLocallyConstant d) :
    IsLocallyConstant (Function.uncurry (factor d)) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  rintro ⟨g,h⟩
  filter_upwards [(ld.comp_continuous continuous_fst).eventually_eq (g,h),
    (ld.comp_continuous continuous_snd).eventually_eq (g,h),
    (ld.comp_continuous continuous_mul).eventually_eq (g,h),
    ((act (d h)).comp_continuous continuous_fst).eventually_eq (g,h)]
    with p h₁ h₂ h₃ h₄
  change d p.1 = d g at h₁
  change d p.2 = d h at h₂
  change d (p.1*p.2) = d (g*h) at h₃
  change p.1 • d h = g • d h at h₄
  change factor d p.1 p.2 = factor d g h
  rw [factor,factor,h₁,h₂,h₃,h₄]

omit [IsTopologicalGroup G] in
theorem inflate_left (ν : G →* Q) (lc : IsLocallyConstant ν)
    (onto : Function.Surjective ν) (h90 : HasH90 ν A)
    (u : G → G → A) (lu : IsLocallyConstant (Function.uncurry u)) (hu : Cocycle u)
    (right : ∀ g n, ν n = 1 → u g n = 1) :
    ∃ d : G → A, IsLocallyConstant d ∧ ∀ n, ν n = 1 → ∀ g,
      u n g = factor d n g ∧ u g n = factor d g n := by
  classical
  have eq (g h k : G) (e : ν h = ν k) : u g h = u g k := by
    have hn : ν (h⁻¹*k) = 1 := by rw [map_mul,map_inv,e,inv_mul_cancel]
    have a := hu g h (h⁻¹*k)
    rw [right _ _ hn,right _ _ hn,smul_one,mul_one,one_mul,mul_inv_cancel_left] at a
    exact a
  let s (i : Q) := (onto i).choose
  have hs (i : Q) : ν (s i) = i := (onto i).choose_spec
  have trivial (i : Q) : ∃ b : A, ∀ n : ν.ker, u n.val (s i) = n.val • b / b := by
    refine h90 (fun n => u n.val (s i))
      (lu.comp_continuous (continuous_subtype_val.prodMk continuous_const)) ?_
    intro n t
    have hn := MonoidHom.mem_ker.mp t.property
    have a := hu n.val t.val (s i)
    rw [right _ _ hn,one_mul,eq n.val (t.val*s i) (s i) (by rw [map_mul,hn,one_mul]),
      mul_comm] at a
    exact a
  let b (i : Q) := if i = 1 then 1 else (trivial i).choose
  have h1 : b 1 = 1 := by simp [b]
  let d := b ∘ ν
  refine ⟨d,lc.comp b,?_⟩
  intro n hn g
  have e : u n g = n • b (ν g) / b (ν g) := by
    by_cases h : ν g = 1
    · rw [right _ _ h,h,h1,smul_one,div_one]
    rw [eq n g (s (ν g)) (hs _).symm]
    have t := (trivial (ν g)).choose_spec ⟨n,hn⟩
    simpa only [b,if_neg h] using t
  constructor
  · simp only [factor,d,Function.comp_apply,map_mul,hn,h1,one_mul,e]
  · simp only [factor,d,Function.comp_apply,map_mul,hn,h1,mul_one,smul_one,div_self',right _ _ hn]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem factor_mul (d e : G → A) (g h : G) :
    factor (d*e) g h = factor d g h * factor e g h := by
  simp only [factor,Pi.mul_apply,smul_mul']
  apply Additive.ofMul.injective
  simp only [ofMul_mul,ofMul_div]
  abel

theorem cyclic_inflate {m : ℕ} [NeZero m]
    (ν : G →* Multiplicative (ZMod m)) (lc : IsLocallyConstant ν)
    (onto : Function.Surjective ν) (h90 : HasH90 ν A)
    (act : ∀ x : A, IsLocallyConstant (fun g : G => g • x))
    (z : G → G → A) (lz : IsLocallyConstant (Function.uncurry z)) (hz : Cocycle z)
    (b : G → A) (lb : IsLocallyConstant b)
    (hb : ∀ g h, ν g = 1 → ν h = 1 → z g h = factor b g h) :
    ∃ (x : A) (a : G → A), (∀ g : G, g • x = x) ∧ IsLocallyConstant a ∧
      ∀ g h, z g h = x ^ carry (ν g).toAdd (ν h).toAdd * factor a g h := by
  obtain ⟨d,ld,hd⟩ := inflate_right ν lc onto z lz hz b lb hb
  let u := fun g h => z g h / factor d g h
  have lu : IsLocallyConstant (Function.uncurry u) :=
    lz.div (factor_lc act ld)
  obtain ⟨e,le,he⟩ := inflate_left ν lc onto h90 u lu (hz.divide d)
    (fun g n hn => div_eq_one.mpr (hd g n hn))
  let w := fun g h => u g h / factor e g h
  obtain ⟨x,r,hx,hr⟩ := cyclic_reduce ν onto w ((hz.divide d).divide e)
    (fun n hn g => ⟨div_eq_one.mpr (he n hn g).1,div_eq_one.mpr (he n hn g).2⟩)
  let t (g : G) := r (ν g).toAdd
  refine ⟨x,d*e*t,hx,(ld.mul le).mul (lc.comp (fun i => r i.toAdd)),?_⟩
  intro g h
  have a := hr g h
  change z g h / factor d g h / factor e g h = _ at a
  rw [factor_mul,factor_mul]
  rw [div_div] at a
  apply Additive.ofMul.injective
  have q := congrArg Additive.ofMul a
  simp only [factor,t,ofMul_mul,ofMul_div] at q ⊢
  rw [eq_add_of_sub_eq q]
  abel

#print axioms cyclic_inflate
end GlobalProof.FF.Brauer
end
