import Wetgeving.Rijk.BurgerlijkWetboek.Boek7.KoopGebreken

/-!
# Burgerlijk Wetboek Boek 7, art. 7:6a: de commerciële garantie

Bron: BWBR0005290, toestand 9 december 2026.
<https://wetten.overheid.nl/BWBR0005290/2026-12-09>

De wet zegt wat de koper in ieder geval krijgt (art. 7:17–7:24). Een garantie van de winkel of de fabrikant komt daar bovenop.
-/

namespace Wetgeving.BurgerlijkWetboek

/-- Wat een garant belooft als de zaak niet voldoet (art. 7:6a lid 7 onder a). -/
@[artikel "7:6a" 7]
inductive Garantiebelofte where
  | prijsTerug | vervangen | herstellen | onderhouden
  /-- Iets anders, zoals een tegoedbon. -/
  | anders
  deriving DecidableEq, Repr

/-- Een toezegging van een verkoper of producent (art. 7:6a). -/
@[artikel "7:6a" 1, artikel "7:6a" 6, artikel "7:6a" 7]
structure Garantietoezegging where
  belofte : Garantiebelofte
  doorVerkoperOfProducent : Bool := true
  /-- Zij staat in het garantiebewijs. -/
  inGarantiebewijs : Bool := true
  /-- Zij stond in reclame die bij of voor het sluiten beschikbaar was. -/
  inReclame : Bool := false
  /-- Lid 6: die reclame is vóór het sluiten gecorrigeerd en dat is op soortgelijke wijze bekendgemaakt. -/
  reclameGecorrigeerd : Bool := false
  /-- Lid 7 onder a: zij geeft iets naast de wettelijke plicht om een goede zaak te leveren. -/
  naastDeWet : Bool := true
  deriving DecidableEq, Repr

namespace Garantietoezegging

/-- Art. 7:6a lid 7 onder a: is dit een commerciële garantie? -/
@[artikel "7:6a" 7]
def commercieleGarantie (g : Garantietoezegging) : Bool := g.doorVerkoperOfProducent && g.belofte != .anders && (g.inGarantiebewijs || g.inReclame) && g.naastDeWet

/-- Art. 7:6a lid 1 en 6: is de garant eraan gebonden? Aan het garantiebewijs altijd, aan reclame tenzij die op tijd is gecorrigeerd. -/
@[artikel "7:6a" 1, artikel "7:6a" 6]
def bindt (g : Garantietoezegging) : Bool := g.commercieleGarantie && (g.inGarantiebewijs || (g.inReclame && !g.reclameGecorrigeerd))

end Garantietoezegging

/-- **"Niet goed, geld terug" in een folder bindt de winkel, ook als het garantiebewijs erover zwijgt.** Zette hij de folder voor de koop recht, dan niet. Een belofte die alleen herhaalt wat de wet al geeft, is geen garantie. -/
theorem art7_6a_folder : let folder : Garantietoezegging := { belofte := .prijsTerug, inGarantiebewijs := false, inReclame := true }
    folder.bindt = true ∧ { folder with reclameGecorrigeerd := true }.bindt = false ∧ { folder with inGarantiebewijs := true, reclameGecorrigeerd := true }.bindt = true ∧ { folder with naastDeWet := false }.bindt = false ∧ { folder with inReclame := false }.bindt = false ∧
    { folder with belofte := .anders }.bindt = false ∧ { folder with doorVerkoperOfProducent := false }.bindt = false := by decide

/-- Wat er in het garantiebewijs staat (art. 7:6a lid 3 en 4). -/
@[artikel "7:6a" 3, artikel "7:6a" 4]
structure Garantiebewijs where
  /-- Lid 3 en lid 7 onder b: persoonlijk gericht, op te slaan, lang genoeg toegankelijk en ongewijzigd weer te geven. -/
  opDuurzameDrager : Bool := art6_230g_duurzaam true true true true
  verstrektOp : Option Dag
  /-- Lid 4: duidelijk en begrijpelijk welke rechten de garantie geeft. -/
  rechtenDuidelijk : Bool := true
  /-- Lid 4 en a: de wettelijke rechten zijn kosteloos en blijven bestaan. -/
  wettelijkeRechtenVermeld : Bool := true
  /-- b -/
  naamEnAdres : Bool := true
  /-- c -/
  procedure : Bool := true
  /-- d -/
  aanduidingZaak : Bool := true
  /-- e -/
  voorwaarden : Bool := true
  deriving DecidableEq, Repr

/-- Art. 7:6a lid 3 en 4: voldoet het bewijs? Het moet er uiterlijk bij de levering zijn. -/
@[artikel "7:6a" 3, artikel "7:6a" 4]
def Garantiebewijs.voldoet (b : Garantiebewijs) (levering : Dag) : Bool :=
  b.opDuurzameDrager && b.verstrektOp.any (· ≤ levering) && b.rechtenDuidelijk && b.wettelijkeRechtenVermeld && b.naamEnAdres && b.procedure && b.aanduidingZaak && b.voorwaarden

/-- Art. 7:6a lid 5: hoe de garantie bindt als het bewijs niet aan de eisen voldoet: gewoon. Het lid noemt alleen de verkoper; leeskeuze: voor de producent geldt hetzelfde, zoals in art. 17 lid 3 van Richtlijn (EU) 2019/771. -/
@[artikel "7:6a" 5]
def Garantietoezegging.bindtMetBewijs (g : Garantietoezegging) (_bewijs : Garantiebewijs) (_levering : Dag) : Bool := g.bindt

/-- **Een slordig garantiebewijs is een fout van de winkel, geen uitweg.** Een bewijs dat na de levering komt of zwijgt over de wettelijke rechten, voldoet niet, en de garantie geldt toch. -/
theorem art7_6a_slordig (g : Garantietoezegging) (d : Dag) (b : Garantiebewijs) : ({ verstrektOp := some (d + 1) } : Garantiebewijs).voldoet d = false ∧ ({ verstrektOp := some d } : Garantiebewijs).voldoet d = true ∧ ({ verstrektOp := none } : Garantiebewijs).voldoet d = false ∧
    ({ verstrektOp := some d, wettelijkeRechtenVermeld := false } : Garantiebewijs).voldoet d = false ∧ ({ verstrektOp := some d, opDuurzameDrager := art6_230g_duurzaam true true true false } : Garantiebewijs).voldoet d = false ∧
    ({ verstrektOp := some d, procedure := false } : Garantiebewijs).voldoet d = false ∧ ({ verstrektOp := some d, naamEnAdres := false } : Garantiebewijs).voldoet d = false ∧ ({ verstrektOp := some d, aanduidingZaak := false } : Garantiebewijs).voldoet d = false ∧
    ({ verstrektOp := some d, voorwaarden := false } : Garantiebewijs).voldoet d = false ∧ ({ verstrektOp := some d, rechtenDuidelijk := false } : Garantiebewijs).voldoet d = false ∧ g.bindtMetBewijs b d = g.bindt := by
  simp [Garantiebewijs.voldoet, art6_230g_duurzaam, Garantietoezegging.bindtMetBewijs, Nat.not_succ_le_self]

/-- Art. 7:6a lid 1: de rechten van de koper: die uit een bindende garantie en daarnaast alle rechten die de wet geeft, zoals in art. 7:22 lid 4. -/
@[artikel "7:6a" 1]
def garantieEnWet {α : Type} (g : Garantietoezegging) (uitGarantie uitWet : List α) : List α := art7_22_lid4_rechten (if g.bindt then uitGarantie else []) uitWet

/-- **"Uw garantie is verlopen" zegt niets over uw wettelijke rechten.** Die blijven staan, wat er ook met de garantie is. -/
theorem art7_6a_verlopen {α : Type} (g : Garantietoezegging) (u w : List α) (x : α) (h : x ∈ w) : x ∈ garantieEnWet g u w := art7_22_lid4_naast _ w x h

/-- Art. 7:6a lid 2: moet de producent zelf herstellen of vervangen? Als hij voor een bepaalde periode duurzaamheid garandeerde en de zaak op dag `d`, binnen die tijd, niet voldoet; volgens art. 7:21. -/
@[artikel "7:6a" 2]
def art7_6a_lid2_producent (duurzaamheidDoorProducent : Bool) (geldigTot : Dag) (g : Koopgebrek) (d : Dag) : Bool := duurzaamheidDoorProducent && decide (d ≤ geldigTot) && (g.magHerstel || g.magVervanging)

/-- **Belooft de fabrikant tien jaar plezier van een wasmachine, dan kan de klant tien jaar bij hem terecht**, niet alleen bij de winkel. Zonder zo'n belofte geeft art. 7:21 alleen rechten tegen de verkoper. -/
theorem art7_6a_wasmachine (d t : Dag) (g : Koopgebrek) (h : d ≤ t) : art7_6a_lid2_producent true t {} d = true ∧ art7_6a_lid2_producent true t {} (t + 1) = false ∧ art7_6a_lid2_producent false t g d = false ∧ art7_6a_lid2_producent true t { herstelOnmogelijk := true, vervangingOnmogelijk := true } d = false ∧
    art7_6a_lid2_producent true t { herstelOnmogelijk := true } d = true := by
  simp [art7_6a_lid2_producent, h, Nat.not_succ_le_self]; decide

end Wetgeving.BurgerlijkWetboek
