module

public import Unconditional.GlobalDimension
public import GlobalProof.FFArInputs

@[expose] public section


/-! Ordinary third cohomology vanishes when every finite module with
the given exponent satisfies the Euler identity. -/
noncomputable section
namespace GlobalProof.FF.GlobalLong
open NewProof NewProof.Selmer
set_option maxHeartbeats 1200000
set_option maxRecDepth 11000
set_option synthInstance.maxHeartbeats 120000
set_option Elab.async false

variable {G R : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CommRing R]
  [CompactSpace G] {n : ℕ}

theorem AllEuler.vanish (e : AllEuler G R n)
    (A : Action R G) (fin : Finite A.M) (hk : ∀ x : A.M, n • x = 0)
    [TopologicalSpace A.M] [DiscreteTopology A.M]
    (ht : Continuous (fun x : G × A.M => A.act x.1 x.2)) : FFH3Zero A ht := by
  intro z hz
  obtain ⟨y,hy,dy⟩ := primitive e A hk (fun g h k => z (g,h,k))
    ((IsLocallyConstant.iff_continuous _).mpr z.continuous) hz
  refine ⟨⟨Function.uncurry y,hy.continuous⟩,?_⟩
  ext ⟨g,h,k⟩
  exact dy g h k

#print axioms AllEuler.vanish
end GlobalProof.FF.GlobalLong
end
