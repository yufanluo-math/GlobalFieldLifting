module

public import NewProof.TemporaryCyclicClosed
public import Mathlib.Tactic.Abel
public import Mathlib.Topology.Algebra.Group.Basic

@[expose] public section


/-! First step in inflation-restriction. A trivialization on the
kernel determines a cochain on the full group which removes all
terms whose second argument lies in the kernel. -/
noncomputable section
namespace GlobalProof.FF.Brauer
open NewProof.Temporary.PT
set_option maxRecDepth 6500
set_option maxHeartbeats 680000
set_option Elab.async false
variable {G A Q : Type} [Group G] [CommGroup A] [MulDistribMulAction G A] [Group Q]

def Cocycle (z : G → G → A) : Prop :=
  ∀ g h k, z g h * z (g*h) k = g • z h k * z g (h*k)

theorem Cocycle.divide {z : G → G → A} (hz : Cocycle z) (b : G → A) :
    Cocycle (fun g h => z g h / factor b g h) := by
  intro g h k
  dsimp only
  rw [smul_div',div_mul_div_comm,div_mul_div_comm,hz,factor_identity]

variable [TopologicalSpace G] [IsTopologicalGroup G]

theorem inflate_right (ν : G →* Q) (lc : IsLocallyConstant ν)
    (onto : Function.Surjective ν)
    (z : G → G → A) (lz : IsLocallyConstant (Function.uncurry z)) (hz : Cocycle z)
    (b : G → A) (lb : IsLocallyConstant b)
    (hb : ∀ g h, ν g = 1 → ν h = 1 → z g h = factor b g h) :
    ∃ d : G → A, IsLocallyConstant d ∧ ∀ g n, ν n = 1 → z g n = factor d g n := by
  classical
  let s (i : Q) : G := if i = 1 then 1 else (onto i).choose
  have hs (i : Q) : ν (s i) = i := by
    by_cases h : i = 1
    · rw [h]; simp [s]
    · simp only [s,if_neg h]; exact (onto i).choose_spec
  let r (g : G) := s (ν g)
  let n (g : G) := (r g)⁻¹*g
  have hn (g) : ν (n g) = 1 := by
    unfold n r
    rw [map_mul,map_inv,hs,inv_mul_cancel]
  let d (g : G) := b 1 * (r g • b (n g)) / z (r g) (n g)
  have hd (g : G) (hg : ν g = 1) : d g = b g := by
    have hr : r g = 1 := by simp [r,s,hg]
    have hn' : n g = g := by unfold n; rw [hr,inv_one,one_mul]
    unfold d
    rw [hr,hn',hb _ _ (map_one ν) hg,factor,one_mul,one_smul]
    apply Additive.ofMul.injective
    simp only [ofMul_mul,ofMul_div]
    abel
  refine ⟨d,?_,?_⟩
  · apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro g
    have ht : Continuous (fun x : G => (r g)⁻¹*x) := continuous_const.mul continuous_id
    filter_upwards [((lc.comp s).eventually_eq g),(lb.comp_continuous ht).eventually_eq g,
      (lz.comp_continuous ((continuous_const (y:=r g)).prodMk ht)).eventually_eq g] with h he h₁ h₂
    change r h = r g at he
    change b ((r g)⁻¹*h) = b ((r g)⁻¹*g) at h₁
    change z (r g) ((r g)⁻¹*h) = z (r g) ((r g)⁻¹*g) at h₂
    unfold d n
    rw [he,h₁,h₂]
  · intro g t ht
    have hr : r (g*t) = r g := by unfold r; rw [map_mul,ht,mul_one]
    have hn' : n (g*t) = n g * t := by unfold n; rw [hr,mul_assoc]
    have eq := hz (r g) (n g) t
    have he : r g * n g = g := mul_inv_cancel_left _ _
    rw [he,hb _ _ (hn g) ht,factor,smul_div',smul_mul',← mul_smul,he] at eq
    rw [factor,hd t ht]
    unfold d
    rw [hr,hn']
    apply Additive.ofMul.injective
    have eq := congrArg Additive.ofMul eq
    simp only [ofMul_mul,ofMul_div] at eq ⊢
    rw [eq_sub_of_add_eq' eq]
    abel

#print axioms inflate_right
end GlobalProof.FF.Brauer
end
