module

public import NewProof.MovingNumberExtension
public import NewProof.LocalUnramified

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-! Scalar H² vanishing in the ordinary local group. -/
noncomputable section
namespace NewProof.Selmer.Standard
open NewProof.Moving.Number
set_option maxRecDepth 6500
set_option maxHeartbeats 290000
variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G]
  {m : ℕ} [NeZero m] [IsTopologicalGroup G] [CompactSpace G]


theorem procyclic {I : Subgroup G} [I.Normal] {φ : G} (u : Local.Unramified I φ)
    (ψ : G →* (ZMod m)ˣ) (he : IsLocallyConstant ψ) (eu : I ≤ ψ.ker)
    (c : G → G → ZMod m) (lc : IsLocallyConstant (Function.uncurry c))
    (hu : ∀ a ∈ I, ∀ x y, c (x*a) y = c x y ∧ c x (y*a) = c x y)
    (h : Normalized ψ c) :
    ∃ z : G → ZMod m, IsLocallyConstant z ∧
      ∀ x y, z (x*y) = z x + (ψ x).val * z y + c x y := by
  obtain ⟨Q,_,_,f,e,d,hf,hd,ef,df,ker⟩ := descend he lc h
  have fu : I ≤ f.ker := fun a ha => ker a (mem_stabilizer (fun x => x ∈ I)
    (fun g hg y => by simpa using (inferInstance : I.Normal).conj_mem g hg y⁻¹)
    (fun _ hx => eu hx) hu a ha)
  obtain ⟨g,hg,gu,gf⟩ := u.finite (⟨f φ,0⟩ : Extension hd)
  let π := Extension.proj hd
  have πg : π.comp g = f := u.unique _ _ (hg.comp π) hf
    (fun x hx => by rw [MonoidHom.mem_ker,MonoidHom.comp_apply,MonoidHom.mem_ker.mp (gu hx),map_one])
    fu (by rw [MonoidHom.comp_apply,gf]; rfl)
  have proj (x : G) : (g x).base = f x := DFunLike.congr_fun πg x
  refine ⟨fun x => (g x).coord,hg.comp Extension.coord,?_⟩
  intro x y
  dsimp only
  rw [map_mul]
  change (g x).coord + (e (g x).base).val * (g y).coord + d (g x).base (g y).base = _
  rw [proj,proj,ef,df]

#print axioms procyclic
end NewProof.Selmer.Standard
