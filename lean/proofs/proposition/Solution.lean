-- trureturing-ref: f756fd7a6fd9869b09ad875b9114a42b6a8d663d
import Target
import D5.S3.Combinatorics.Graph.DegreeMonotone.CaroDegreeMonotoneExtremalRefutation

private theorem caroLauriZarbScore_eq (sizes : List ℕ) :
    CaroLauriZarbDegreeMonotone.edgeCount sizes =
      D5.S3.Combinatorics.Graph.StarDecompositions.Finite.edgeCount sizes := by
  induction sizes with
  | nil => rfl
  | cons a tail ih =>
    simp only [CaroLauriZarbDegreeMonotone.edgeCount,
      D5.S3.Combinatorics.Graph.StarDecompositions.Finite.edgeCount, ih]

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro target
  apply D5.S3.Combinatorics.Graph.CaroDegreeMonotoneExtremalRefutation.result
  right
  intro k n hk hn
  obtain ⟨m, graphMaximum, partMaximum⟩ := target k n hk hn
  refine ⟨m, graphMaximum, ?_⟩
  simpa only [CaroLauriZarbDegreeMonotone.distinctPartEdgeCounts,
    D5.S3.Combinatorics.Graph.CaroDegreeMonotoneExtremalRefutation.distinctPartEdgeCounts,
    CaroLauriZarbDegreeMonotone.ValidParts,
    D5.S3.Combinatorics.Graph.CaroDegreeMonotoneExtremalRefutation.ValidParts,
    caroLauriZarbScore_eq] using partMaximum
