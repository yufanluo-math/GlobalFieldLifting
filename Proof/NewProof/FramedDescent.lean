module

public import NewProof.FramedJacobian
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 300000


/-!
# Descent of the special fibre and a surviving minor

The coefficient extension is allowed to be ramified. Reduction of the
extended presentation is taken at the new residue field, and contraction
is then applied separately to the field extension.
-/
noncomputable section
namespace NewProof.Framed
open MvPowerSeries

variable {W S k L σ : Type*} [CommRing W] [CommRing S] [Field k] [Field L]
    [Algebra W S] [Algebra k L] [IsLocalRing S] [IsLocalHom (algebraMap W S)]
    [Module.Free W S] [Module.Finite W S] [Finite L]
    {r : ℕ}

omit [Finite L] [IsLocalRing S] [IsLocalHom (algebraMap W S)] [Module.Free W S] [Module.Finite W S] in
theorem image_reduction (red : W →+* k) (red' : S →+* L)
    (h : red'.comp (algebraMap W S) = (algebraMap k L).comp red)
    (J : Ideal (MvPowerSeries σ W))
    (T : Fin r → MvPowerSeries σ S)
    (he : J.map (MvPowerSeries.map (algebraMap W S)) = Ideal.span (Set.range T)) :
    (J.map (MvPowerSeries.map red)).map (MvPowerSeries.map (algebraMap k L)) =
      Ideal.span (Set.range fun j => MvPowerSeries.map red' (T j)) := by
  rw [← residue_map_ideal _ _ _ _ h J,he,image_family]

theorem prime_descent (A : Ideal (MvPowerSeries σ k))
    (ha : (A.map (MvPowerSeries.map (algebraMap k L))).IsPrime) : A.IsPrime := by
  have hc := series_contract (R := k) (S := L) σ A
  exact hc ▸ (Ideal.IsPrime.comap (MvPowerSeries.map (algebraMap k L))
    (K := A.map (MvPowerSeries.map (algebraMap k L))))

theorem descend_presentation (red : W →+* k) (red' : S →+* L)
    (h : red'.comp (algebraMap W S) = (algebraMap k L).comp red)
    (J : Ideal (MvPowerSeries σ W))
    (T : Fin r → MvPowerSeries σ S)
    (he : J.map (MvPowerSeries.map (algebraMap W S)) = Ideal.span (Set.range T))
    (hp : (Ideal.span (Set.range fun j => MvPowerSeries.map red' (T j))).IsPrime)
    (a : Fin r ↪ σ)
    (hm : (partials a (fun j => MvPowerSeries.map red' (T j))).det ∉
      Ideal.span (Set.range fun j => MvPowerSeries.map red' (T j))) :
    ∃ F : Fin r → MvPowerSeries σ W, J = Ideal.span (Set.range F) ∧
      (J.map (MvPowerSeries.map red)).IsPrime ∧
      MvPowerSeries.map red (partials a F).det ∉ J.map (MvPowerSeries.map red) := by
  obtain ⟨F,hF⟩ := series_descend J T he
  let f := MvPowerSeries.map (σ := σ) (algebraMap k L)
  let A := J.map (MvPowerSeries.map red)
  have he' := image_reduction red red' h J T he
  have hA : (A.map f).IsPrime := he'.symm ▸ hp
  refine ⟨F,hF,prime_descent A hA,?_⟩
  intro hz
  have hm' : (partials a (fun j => MvPowerSeries.map red' (T j))).det ∉ A.map f := by
    rw [show A.map f = _ from he']; exact hm
  let G := fun j => f (MvPowerSeries.map red (F j))
  have hG : A.map f = Ideal.span (Set.range G) := by
    unfold A
    rw [hF,image_family,image_family]
  apply minor_change (A.map f) a G _ hG he' hm'
  have hx := Ideal.mem_map_of_mem f hz
  unfold f at hx
  rw [minor_map,minor_map] at hx
  exact hx

#print axioms descend_presentation
end NewProof.Framed
