module

public import ActualAdicCompactDefect

@[expose] public section


/-! Exactness of the actual finite trace-zero coefficient layers. The
surjectivity proof repairs one diagonal entry, for all characteristics. -/

noncomputable section

namespace LiftingAudit

open Matrix

variable {R S ι : Type*} [CommRing R] [CommRing S] [Fintype ι] [DecidableEq ι]

def traceZeroMap (f : R →+* S) : principalTraceZero ι R →+ principalTraceZero ι S where
  toFun X := ⟨f.mapMatrix X.val, by
    change (f.mapMatrix X.val).trace = 0
    have hf : (f.mapMatrix X.val).trace = f X.val.trace := (AddMonoidHom.map_trace f X.val).symm
    exact hf.trans ((congrArg f X.prop).trans (map_zero f))⟩
  map_zero' := Subtype.ext (map_zero f.mapMatrix)
  map_add' X Y := Subtype.ext (map_add f.mapMatrix X.val Y.val)

theorem traceZeroMap_surjective (f : R →+* S) (hf : Function.Surjective f) (i₀ : ι) :
    Function.Surjective (traceZeroMap (ι := ι) f) := by
  intro X
  choose entries he using fun i j => hf (X.val i j)
  let Y : Matrix ι ι R := Matrix.of entries
  have hy : f.mapMatrix Y = X.val := Matrix.ext he
  have htr : f Y.trace = 0 := by
    have h := AddMonoidHom.map_trace f Y
    change f Y.trace = (f.mapMatrix Y).trace at h
    exact h.trans ((congrArg Matrix.trace hy).trans X.prop)
  let Z : Matrix ι ι R := Y - Matrix.single i₀ i₀ Y.trace
  have hz : Z.trace = 0 := by
    change (Y - Matrix.single i₀ i₀ Y.trace).trace = 0
    rw [Matrix.trace_sub, Matrix.trace_single_eq_same, sub_self]
  refine ⟨⟨Z, hz⟩, Subtype.ext ?_⟩
  change f.mapMatrix (Y - Matrix.single i₀ i₀ Y.trace) = X.val
  rw [map_sub, hy]
  have hs : f.mapMatrix (Matrix.single i₀ i₀ Y.trace) = 0 := by
    apply Matrix.ext
    intro i j
    change f (Matrix.single i₀ i₀ Y.trace i j) = 0
    rw [Matrix.single_apply]
    split
    · exact htr
    · exact map_zero f
  rw [hs, sub_zero]

variable (π : R) (a b : ℕ)

def principalTraceZeroShift : principalTraceZero ι (PrincipalAdicQuotient π b) →+
    principalTraceZero ι (PrincipalAdicQuotient π (a + b)) where
  toFun X := ⟨principalMatrixShift π a b X.val, by
    change (principalMatrixShift π a b X.val).trace = 0
    rw [principalMatrixShift_trace, show X.val.trace = 0 from X.prop, map_zero]⟩
  map_zero' := Subtype.ext (principalMatrixShift_zero π a b)
  map_add' X Y := Subtype.ext (principalMatrixShift_add π a b X.val Y.val)

omit [DecidableEq ι] in
theorem principalTraceZeroShift_injective [IsDomain R] (hπ : π ≠ 0) :
    Function.Injective (principalTraceZeroShift (ι := ι) π a b) := by
  intro X Y h
  apply Subtype.ext
  apply Matrix.ext
  intro i j
  exact principalAdicShift_injective π hπ a b (congrArg (fun Z => Z.val i j) h)

theorem principalTraceZeroShift_exact [IsDomain R] (hπ : π ≠ 0) :
    Function.Exact (principalTraceZeroShift (ι := ι) π a b)
      (traceZeroMap (principalAdicReduce π (Nat.le_add_right a b))) := by
  intro X
  constructor
  · intro hX
    have h (i j : ι) : principalAdicReduce π (Nat.le_add_right a b) (X.val i j) = 0 :=
      congrArg (fun Z => Z.val i j) hX
    choose y hy using fun i j => (principalAdicShift_range π a b (X.val i j)).mpr (h i j)
    let Y : Matrix ι ι (PrincipalAdicQuotient π b) := Matrix.of y
    have he : principalMatrixShift π a b Y = X.val := Matrix.ext hy
    have htr : principalAdicShift π a b Y.trace = 0 :=
      (principalMatrixShift_trace π a b Y).symm.trans ((congrArg Matrix.trace he).trans X.prop)
    have hytr : Y.trace = 0 := principalAdicShift_injective π hπ a b (htr.trans (map_zero _).symm)
    exact ⟨⟨Y, hytr⟩, Subtype.ext he⟩
  · rintro ⟨Y, rfl⟩
    exact Subtype.ext (Matrix.ext fun i j => principalAdicShift_reduce π a b (Y.val i j))

#print axioms traceZeroMap_surjective
#print axioms principalTraceZeroShift_injective
#print axioms principalTraceZeroShift_exact

end LiftingAudit
