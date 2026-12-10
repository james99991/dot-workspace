import H452Through1644Linked
open BB6.H452
def main : IO Unit := do
  for p in [dTwo1100Terminal, dTwo1644Data1, dTwo1644Data2, dTwo1644Data3, dTwo1644Data4] do
    IO.println (String.intercalate "," (List.map toString (p.N :: p.head :: p.tailWidths ++ [2])))
