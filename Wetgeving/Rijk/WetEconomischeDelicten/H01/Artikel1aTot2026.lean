import Basis.Kalender
import Wetgeving.Rijk.WetEconomischeDelicten.H02.Straffen

/-!
# Wet op de economische delicten, art. 1a tot 10 november 2026: overbrenging van afvalstoffen

Bron: BWBR0002063, toestand van 1 augustus 2026, en Stb. 2026, 330.

Op 10 november 2026 kreeg art. 10.60 Wet milieubeheer een nieuwe tekst, bij Verordening (EU) 2024/1157. De leden kregen een andere inhoud,
en art. 1a deelt ze sindsdien anders in. Art. V van Stb. 2026, 330 houdt het oude recht in stand:

1. "In de gevallen, bedoeld in artikel 85, derde lid," van die verordening: overbrengingen waarvan is kennisgegeven volgens Verordening (EG)
   nr. 1013/2006 en waarvoor de bevoegde autoriteit van bestemming vóór 21 mei 2026 een ontvangstbevestiging gaf.
2. "voor zover het betrekking heeft op artikel 37" van de oude verordening, tot en met 21 mei 2027.
-/

namespace Wetgeving.WetEconomischeDelicten

open Wetgeving.WetboekVanStrafrecht (Feitsoort)

/-- Art. 1a tot 10 november 2026: wat onder 1°, 2° en 3° over art. 10.60 Wet milieubeheer stond. -/
def art1aTot2026_overbrenging : Art1a_Categorie → List Bepaling
  | .onder1 => bepalingen!"10.60 lid 1,2,3,4"
  | .onder2 => bepalingen!"10.60 lid 5 onder a,c; 10.60 lid 5 onder b (in verbinding met onder a)"
  | .onder3 => bepalingen!"10.60 lid 6 onder a; 10.60 lid 6 onder b (in verbinding met onder a); 10.60 lid 7 onder a,c; \
      10.60 lid 7 onder b (in verbinding met onder a)"

/-- Een overbrenging van afvalstoffen, voor zover het overgangsrecht ernaar kijkt. -/
structure Overbrenging where
  /-- Kennisgeving volgens art. 4 Verordening (EG) nr. 1013/2006: de dag waarop de bevoegde autoriteit van bestemming de ontvangst bevestigde
  (art. 8 van die verordening). -/
  ontvangstbevestiging : Option Datum := none
  /-- Het gaat om art. 37 van de oude verordening: uitvoer van afvalstoffen van de "groene lijst" naar landen buiten de OESO. -/
  artikel37 : Bool := false
  /-- De dag van het feit. -/
  dag : Datum
  deriving DecidableEq, Repr

/-- Art. V Stb. 2026, 330: blijft het recht van voor 10 november 2026 van toepassing? -/
def Overbrenging.oudRecht (o : Overbrenging) : Bool :=
  decide (o.dag.nr < Datum.nr ⟨2026, 11, 10⟩) ||
    o.ontvangstbevestiging.any (fun d => decide (d.nr < Datum.nr ⟨2026, 5, 21⟩)) ||
    (o.artikel37 && decide (o.dag.nr ≤ Datum.nr ⟨2027, 5, 21⟩))

/-- Overtreding van een lid van art. 10.60 Wet milieubeheer, in de tekst die voor de overbrenging geldt: onder welke categorieën van art. 1a zij
valt. Bij onderdeel b gaat het om de verbinding met onderdeel a. -/
def Overbrenging.categorieen (o : Overbrenging) (lid : Nat) (onder : Option Char) : List Categorie :=
  let s := "in verbinding met onder a"
  if o.oudRecht then
    ([.onder1, .onder2, .onder3].filter fun c =>
      (art1aTot2026_overbrenging c).any fun b => b.omvat nr!"10.60" (some lid) onder && b.voorwaarde.all (· == s)).map .art1a
  else ({ wet := .wetMilieubeheer, artikel := nr!"10.60", lid := some lid, onder, vervuld := [s] } : Voorschrift).categorieen

/-- Wie voor 21 mei 2026 een ontvangstbevestiging kreeg, houdt het oude recht, hoe lang de overbrenging ook duurt. -/
theorem overbrenging_bevestigd (o : Overbrenging) (h : o.ontvangstbevestiging = some ⟨2026, 5, 20⟩) : o.oudRecht = true := by
  have : decide ((⟨2026, 5, 20⟩ : Datum).nr < Datum.nr ⟨2026, 5, 21⟩) = true := by decide +kernel
  simp [Overbrenging.oudRecht, h, this]

/-- Een bevestiging op 21 mei 2026 is te laat, en ook het oude art. 37 houdt na 21 mei 2027 op. -/
theorem overbrenging_grenzen :
    ({ ontvangstbevestiging := some ⟨2026, 5, 21⟩, dag := ⟨2026, 11, 10⟩ } : Overbrenging).oudRecht = false ∧
    ({ dag := ⟨2026, 11, 9⟩ } : Overbrenging).oudRecht = true ∧
    ({ artikel37 := true, dag := ⟨2027, 5, 21⟩ } : Overbrenging).oudRecht = true ∧
    ({ artikel37 := true, dag := ⟨2027, 5, 22⟩ } : Overbrenging).oudRecht = false := by decide +kernel

/-- **Het nummer van het lid zegt zonder datum niets over de straf.** Lid 5, 6 en 7 vallen sinds 10 november 2026 een categorie hoger dan de leden met
dat nummer daarvoor. -/
theorem overbrenging_hoger :
    let oud : Overbrenging := { dag := ⟨2026, 11, 9⟩ }
    let nieuw : Overbrenging := { dag := ⟨2026, 11, 10⟩ }
    [5, 6, 7].map (oud.categorieen · (some 'a')) = [[.art1a .onder2], [.art1a .onder3], [.art1a .onder3]] ∧
    [5, 6, 7].map (nieuw.categorieen · (some 'a')) = [[.art1a .onder1], [.art1a .onder2], [.art1a .onder2]] := by decide +kernel

/-- **Onder het nieuwe recht kan elk lid een misdrijf zijn.** Tot 10 november 2026 bleven lid 6 en 7 ook met opzet een overtreding. -/
theorem overbrenging_altijdMisdrijfBijOpzet :
    (∀ l ∈ [1, 2, 3, 4, 5, 6, 7, 8], (({ dag := ⟨2026, 11, 10⟩ } : Overbrenging).categorieen l (some 'a')).map (art2_feitsoort · true) =
      [Feitsoort.misdrijf]) ∧
    (∀ l ∈ [6, 7], (({ dag := ⟨2026, 11, 9⟩ } : Overbrenging).categorieen l (some 'a')).map (art2_feitsoort · true) =
      [Feitsoort.overtreding]) := by decide +kernel

end Wetgeving.WetEconomischeDelicten
