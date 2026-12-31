module

public import Unconditional.GlobalEuler

@[expose] public section


/-! An explicit exact sequence ending in the kernel of the map on H². -/
noncomputable section
namespace GlobalProof.FF.GlobalLong
open NewProof NewProof.Selmer
set_option maxHeartbeats 900000
set_option maxRecDepth 11000
set_option synthInstance.maxHeartbeats 120000
set_option Elab.async false

variable {R G : Type} [CommRing R] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A B C : Action R G} {i : A.Hom B} {r : B.Hom C} (h : Action.Exact i r)
include h

theorem conn_d (x : C.M) : connecting h (C.d x) = 0 := by
  obtain ⟨y,rfl⟩ := h.onto x
  exact (exact_z_connecting h _).mpr ⟨B.d y,r.zd y⟩

def conn2 : C.H1 →ₗ[R] (h2 i).ker :=
  C.d.range.liftQ ((connecting h).codRestrict _ (fun z => (exact_connecting_h2 h _).mpr ⟨z,rfl⟩))
    (by rintro _ ⟨x,rfl⟩; exact Subtype.ext (conn_d h x))

theorem conn2_cl (z : C.cycles) : (conn2 h (C.cl z)).val = connecting h z := rfl

theorem conn2_onto : Function.Surjective (conn2 h) := by
  intro x
  obtain ⟨z,hz⟩ := (exact_connecting_h2 h _).mp x.property
  exact ⟨C.cl z,Subtype.ext hz⟩

theorem conn2_exact : Function.Exact r.h1 (conn2 h) := by
  intro x
  constructor
  · intro hx
    obtain ⟨z,rfl⟩ := C.d.range.mkQ_surjective x
    obtain ⟨y,hy⟩ := (exact_z_connecting h z).mp (congrArg Subtype.val hx)
    exact ⟨B.cl y,(r.on_class y).trans (congrArg C.cl hy)⟩
  · rintro ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := B.d.range.mkQ_surjective x
    exact Subtype.ext ((exact_z_connecting h _).mpr ⟨y,rfl⟩)

end GlobalProof.FF.GlobalLong
end
