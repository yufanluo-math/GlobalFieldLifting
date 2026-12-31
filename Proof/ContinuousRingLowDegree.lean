module

public import ContinuousCochainExactness
public import Mathlib.Tactic

@[expose] public section


/-! Actual continuous low-degree cohomology over a commutative ring.
This extends the field-valued development to the literal finite DVR
coefficient modules in `c:thm:buffered`. All differentials and quotient
maps are constructed; no cohomological or arithmetic vanishing is input.
-/
noncomputable section
namespace ContinuousRingLowDegree
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000
set_option linter.unusedSectionVars false
variable (F G V : Type*) [CommRing F] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable [AddCommGroup V] [Module F V] [TopologicalSpace V] [DiscreteTopology V]
local instance : IsTopologicalAddGroup V :=
  { toContinuousAdd := inferInstance, toContinuousNeg := inferInstance }
local instance : ContinuousConstSMul F V := ⟨fun _ => continuous_of_discreteTopology⟩

variable (rho : G →* (V ≃ₗ[F] V))
variable (hact : Continuous (fun p : G×V => rho p.1 p.2))

abbrev C1 := C(G,V)
abbrev C2 := C(G×G,V)
abbrev C3 := C(G×G×G,V)

theorem action_mul (g h : G) (v : V) : rho (g*h) v=rho g (rho h v) := by rw [map_mul]; rfl

def dZero : V →ₗ[F] C1 G V where
  toFun v := ⟨fun g => rho g v-v,(hact.comp (continuous_id.prodMk continuous_const)).sub continuous_const⟩
  map_add' v w := by
    ext g
    change rho g (v+w)-(v+w)=(rho g v-v)+(rho g w-w)
    rw [map_add]
    abel
  map_smul' a v := by
    ext g
    change rho g (a • v)-a • v=a • (rho g v-v)
    rw [map_smul,smul_sub]

def dOne : C1 G V →ₗ[F] C2 G V where
  toFun f := ⟨fun p => rho p.1 (f p.2)-f (p.1*p.2)+f p.1,
    ((hact.comp (continuous_fst.prodMk (f.continuous.comp continuous_snd))).sub
      (f.continuous.comp continuous_mul)).add (f.continuous.comp continuous_fst)⟩
  map_add' f t := by
    ext p
    rcases p with ⟨g,h⟩
    change rho g (f h+t h)-(f (g*h)+t (g*h))+(f g+t g)=
      (rho g (f h)-f (g*h)+f g)+(rho g (t h)-t (g*h)+t g)
    rw [map_add]
    abel
  map_smul' a f := by
    ext p
    rcases p with ⟨g,h⟩
    change rho g (a • f h)-a • f (g*h)+a • f g=a • (rho g (f h)-f (g*h)+f g)
    rw [map_smul,smul_add,smul_sub]

def dTwo : C2 G V →ₗ[F] C3 G V where
  toFun c := ⟨fun p => rho p.1 (c p.2)-c (p.1*p.2.1,p.2.2)+c (p.1,p.2.1*p.2.2)-c (p.1,p.2.1),
    (((hact.comp (continuous_fst.prodMk (c.continuous.comp continuous_snd))).sub
      (c.continuous.comp ((continuous_fst.mul (continuous_fst.comp continuous_snd)).prodMk
        (continuous_snd.comp continuous_snd)))).add
      (c.continuous.comp (continuous_fst.prodMk
        ((continuous_fst.comp continuous_snd).mul (continuous_snd.comp continuous_snd))))).sub
      (c.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))⟩
  map_add' c t := by
    ext p
    rcases p with ⟨g,h,k⟩
    change rho g (c (h,k)+t (h,k))-(c (g*h,k)+t (g*h,k))+
      (c (g,h*k)+t (g,h*k))-(c (g,h)+t (g,h))=
      (rho g (c (h,k))-c (g*h,k)+c (g,h*k)-c (g,h))+
        (rho g (t (h,k))-t (g*h,k)+t (g,h*k)-t (g,h))
    rw [map_add]
    abel
  map_smul' a c := by
    ext p
    rcases p with ⟨g,h,k⟩
    change rho g (a • c (h,k))-a • c (g*h,k)+a • c (g,h*k)-a • c (g,h)=
      a • (rho g (c (h,k))-c (g*h,k)+c (g,h*k)-c (g,h))
    rw [map_smul,smul_sub,smul_add,smul_sub]

theorem dOne_comp_dZero : (dOne F G V rho hact).comp (dZero F G V rho hact)=0 := by
  ext v p
  rcases p with ⟨g,h⟩
  change rho g (rho h v-v)-(rho (g*h) v-v)+(rho g v-v)=0
  rw [action_mul,map_sub]
  abel

theorem dTwo_comp_dOne : (dTwo F G V rho hact).comp (dOne F G V rho hact)=0 := by
  ext f p
  rcases p with ⟨g,h,k⟩
  change rho g (rho h (f k)-f (h*k)+f h)-
    (rho (g*h) (f k)-f ((g*h)*k)+f (g*h))+
    (rho g (f (h*k))-f (g*(h*k))+f g)-
    (rho g (f h)-f (g*h)+f g)=0
  rw [map_add,map_sub,action_mul,mul_assoc]
  abel

abbrev Z1 := LinearMap.ker (dOne F G V rho hact)
abbrev Z2 := LinearMap.ker (dTwo F G V rho hact)

def zeroToZ1 : V →ₗ[F] Z1 F G V rho hact :=
  (dZero F G V rho hact).codRestrict (Z1 F G V rho hact) (by
    intro v
    exact LinearMap.congr_fun (dOne_comp_dZero F G V rho hact) v)

def oneToZ2 : C1 G V →ₗ[F] Z2 F G V rho hact :=
  (dOne F G V rho hact).codRestrict (Z2 F G V rho hact) (by
    intro f
    exact LinearMap.congr_fun (dTwo_comp_dOne F G V rho hact) f)

abbrev H1 := Z1 F G V rho hact ⧸ LinearMap.range (zeroToZ1 F G V rho hact)
abbrev H2 := Z2 F G V rho hact ⧸ LinearMap.range (oneToZ2 F G V rho hact)

theorem class1_zero_iff (z : Z1 F G V rho hact) :
    (Submodule.Quotient.mk z : H1 F G V rho hact)=0 ↔ ∃ v : V, dZero F G V rho hact v=z.val := by
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨v,hv⟩
    exact ⟨v,congrArg Subtype.val hv⟩
  · rintro ⟨v,hv⟩
    exact ⟨v,Subtype.ext hv⟩

theorem class2_zero_iff (z : Z2 F G V rho hact) :
    (Submodule.Quotient.mk z : H2 F G V rho hact)=0 ↔ ∃ f : C1 G V, dOne F G V rho hact f=z.val := by
  rw [Submodule.Quotient.mk_eq_zero]
  constructor
  · rintro ⟨f,hf⟩
    exact ⟨f,congrArg Subtype.val hf⟩
  · rintro ⟨f,hf⟩
    exact ⟨f,Subtype.ext hf⟩

#print axioms dOne_comp_dZero
#print axioms dTwo_comp_dOne
#print axioms zeroToZ1
#print axioms oneToZ2
#print axioms class1_zero_iff
#print axioms class2_zero_iff
end ContinuousRingLowDegree
