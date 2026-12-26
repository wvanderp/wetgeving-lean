import Wetgeving.Rijk.WetboekVanStrafrecht.Boek1.Straffen
import Wetgeving.Rijk.Arbeidsomstandighedenwet.H02.Beleid
import Wetgeving.Rijk.Arbeidsomstandighedenwet.H05.Bevelen

/-!
# Arbeidsomstandighedenwet, art. 32–34: wat strafbaar of beboetbaar is, en hoe hoog de boete is

Bron: BWBR0010346, toestand van 1 juli 2026.
<https://wetten.overheid.nl/BWBR0010346/2026-07-01>

De bedragen per overtreding staan in een beleidsregel (art. 34 lid 10) en zijn hier invoer. Bedragen zijn hele euro's.
-/

namespace Wetgeving.Arbeidsomstandighedenwet

open Wetgeving.Kalender (jarenLater)
open WetEconomischeDelicten (Nummer Bepaling)
open WetboekVanStrafrecht (Boetecategorie art23_lid4_bedrag)

/-! ## Strafbaar (art. 32) -/

/-- Een handelen of nalaten van de werkgever in strijd met de wet (art. 32). -/
@[artikel "32"]
structure Gevaarzetting where
  inStrijdMetWet : Bool
  /-- Levensgevaar of ernstige schade aan de gezondheid van een werknemer ontstaat, of is te verwachten. -/
  ernstigGevolg : Bool
  /-- De werkgever weet dat, of moet het redelijkerwijs weten. -/
  wistOfMoestWeten : Bool
  deriving DecidableEq, Repr

/-- Art. 32: verboden. -/
@[artikel "32"]
def Gevaarzetting.verboden (g : Gevaarzetting) : Bool := g.inStrijdMetWet && g.ernstigGevolg && g.wistOfMoestWeten

/-- **Er hoeft niets te zijn gebeurd.** Dat ernstige schade te verwachten is, is genoeg; een ongeluk zonder overtreding of zonder dat de werkgever het kon weten, valt er buiten. -/
theorem gevaarzetting_drieEisen (s e w : Bool) : (Gevaarzetting.mk s e w).verboden = true ↔ s = true ∧ e = true ∧ w = true := by simp [Gevaarzetting.verboden, and_assoc]

/-! ## Beboetbaar (art. 33) -/

/-- Art. 33 lid 1: de bepalingen waarvan niet naleven een overtreding is. -/
@[artikel "33" 1]
def art33_lid1 : List Bepaling :=
  bepalingen!"3; 4 lid 1; 5; 6 lid 1 (eerste volzin); 8; 9 lid 1,2; 10; 11; 12 lid 1,2; 13 lid 1 (eerste volzin); 13 lid 2,3,4,9,10; 13 lid 7 onder b; \
    14 lid 1,4,5; 14 lid 2 onder a,b,c,d,e,f; 14 lid 3 (tweede zin); 14a lid 2,3; 15 lid 1,3; 18; 19"

/-- Art. 33 lid 2: alleen als een algemene maatregel van bestuur het zegt. -/
@[artikel "33" 2]
def art33_lid2 : List Bepaling := bepalingen!"6 lid 1 (tweede volzin); 16 lid 10"

/-- Art. 14 lid 15 en 14a lid 4: overtredingen van de bedrijfsarts, andere deskundigen en werknemers van een arbodienst. -/
@[artikel "14" 15, artikel "14a" 4]
def overtredingDeskundigen : List Bepaling := bepalingen!"14 lid 2 onder g,h,i,j; 14 lid 3 (eerste zin); 14a lid 4"

/-- Art. 33 lid 1 en 2, 14 lid 15 en 14a lid 4: niet naleven is een overtreding. `aangewezen`: een algemene maatregel van bestuur merkt het aan als overtreding (lid 2). -/
@[artikel "33" 1, artikel "33" 2, artikel "14" 15, artikel "14a" 4]
def beboetbaar (artikel : Nummer) (lid : Option Nat := none) (onder : Option Char := none) (aangewezen : Bool := false) : Bool :=
  (art33_lid1 ++ overtredingDeskundigen).any (·.omvat artikel lid onder) || (aangewezen && art33_lid2.any (·.omvat artikel lid onder))

/-- De artikelen van hoofdstuk 2 tot en met 4 en art. 44, met het aantal leden. -/
def verplichtingen : List (Nummer × Option Nat) :=
  [(nr!"3", 4), (nr!"4", 2), (nr!"5", 6), (nr!"6", 1), (nr!"8", 5), (nr!"9", 3), (nr!"10", 0), (nr!"11", 0), (nr!"12", 5), (nr!"13", 10), (nr!"14", 5), (nr!"14a", 4), (nr!"15", 3),
    (nr!"15a", 0), (nr!"18", 0), (nr!"19", 2), (nr!"44", 0)].flatMap fun (a, n) => if n = 0 then [(a, none)] else (List.range n).map fun l => (a, some (l + 1))

/-- **Voor deze plichten van de werkgever bestaat geen boete**: de werkplek aanpassen voor wie bij een eigenrisicodrager ziekengeld krijgt (art. 4 lid 2), de rechten bij een bezoek van de toezichthouder en het
meedelen van een beschikking (art. 12 lid 3–5), de onafhankelijkheid en bescherming van de preventiemedewerker (art. 13 lid 5), stukken laten inzien (art. 15a) en kosten niet op werknemers afwentelen
(art. 44). Ook het melden van beroepsziekten door de bedrijfsarts (art. 9 lid 3) staat er niet bij. De andere leden
in de uitkomst richten zich niet tot de werkgever of omschrijven alleen iets. -/
theorem geenBoete : verplichtingen.filter (fun (a, l) => !(beboetbaar a l || ("abcdefghij".toList.any fun c => beboetbaar a l (some c)))) =
    [(nr!"4", some 2), (nr!"9", some 3), (nr!"12", some 3), (nr!"12", some 4), (nr!"12", some 5), (nr!"13", some 5), (nr!"13", some 6), (nr!"13", some 8), (nr!"14a", some 1), (nr!"15", some 2), (nr!"15a", none),
      (nr!"44", none)] := by decide +kernel

/-- **Bij drie plichten is er een boete zonder voorafgaande eis mogelijk, en kan er ook geen eis worden gesteld**: ongevallen melden en bijhouden (art. 9 lid 1 en 2), gevaar voor derden (art. 10) en het doorsturen van
het toetsingsadvies (art. 14 lid 3). Andersom kan voor art. 4 lid 2 wel een eis worden gesteld maar geen boete volgen. -/
theorem eis_boete_verschil : verplichtingen.filter (fun (a, l) => beboetbaar a l && !eisMogelijk a l) = [(nr!"9", some 1), (nr!"9", some 2), (nr!"10", none), (nr!"14", some 3)] ∧
    verplichtingen.filter (fun (a, l) => !beboetbaar a l && eisMogelijk a l) = [(nr!"4", some 2)] := by decide +kernel

/-- **Het raadplegen van werknemers is sinds 1 juli 2026 beboetbaar**: `art33_overtreding` en de lijst van art. 33 lid 1 zeggen hetzelfde over art. 12 en 15. -/
theorem art33_lijst_overeen (r b : Bool) : art33_overtreding ⟨2026, 7, 1⟩ r b = ((beboetbaar nr!"12" (some 1) && beboetbaar nr!"12" (some 2) && !r) || (beboetbaar nr!"15" (some 1) && beboetbaar nr!"15" (some 3) && !b)) := by
  cases r <;> cases b <;> decide +kernel

/-! ## De hoogte (art. 34 lid 3–10) -/

/-- Art. 34 lid 3 en 4: de categorie van het maximum: de vijfde, en bij art. 6 lid 1 de zesde. -/
@[artikel "34" 3, artikel "34" 4]
def boetecategorie (zwareOngevallen : Bool) : Boetecategorie := if zwareOngevallen then .zesde else .vijfde

/-- Art. 34 lid 3 en 4 met art. 23 lid 4 Wetboek van Strafrecht: het hoogste bedrag. -/
@[artikel "34" 3, artikel "34" 4]
def maximumBoete (zwareOngevallen : Bool) : Nat := art23_lid4_bedrag (boetecategorie zwareOngevallen)

/-- Een eerdere overtreding (art. 34 lid 5–9). -/
@[artikel "34" 5, artikel "34" 7, artikel "34" 8, artikel "34" 9]
structure EerdereOvertreding where
  geconstateerd : Dag
  /-- Dezelfde verplichting, of een soortgelijke die bij algemene maatregel van bestuur is aangewezen. -/
  soortgelijk : Bool
  /-- De boete is onherroepelijk, of een strafrechtelijke sanctie voor een feit van art. 6 lid 3 (lid 8). -/
  onherroepelijk : Bool
  /-- Aangewezen als ernstige overtreding. -/
  ernstig : Bool := false
  deriving DecidableEq, Repr

vereist Arbeidsomstandighedenbesluit voor EerdereOvertreding omdat "art. 34 lid 5 en 6: soortgelijke en ernstige overtredingen"

/-- Art. 34 lid 5 en 9: hoe ver de eerdere constatering mag terugliggen, in jaren. -/
@[artikel "34" 5, artikel "34" 9]
def EerdereOvertreding.tijdvak (e : EerdereOvertreding) : Nat := if e.ernstig then 10 else 5

/-- Art. 34 lid 5, 7, 8 en 9: telt zij mee bij een overtreding die op dag `d` is geconstateerd? -/
@[artikel "34" 5, artikel "34" 7, artikel "34" 8, artikel "34" 9]
def EerdereOvertreding.telt (e : EerdereOvertreding) (d : Dag) : Bool := e.soortgelijk && e.onherroepelijk && decide (e.geconstateerd < d) && decide (d ≤ jarenLater e.geconstateerd e.tijdvak)

/-- Art. 34 lid 5–7: de verhoging in procenten: 100 bij één eerdere overtreding, 200 als beide ernstig zijn, en 200 bij twee of meer. -/
@[artikel "34" 5, artikel "34" 6, artikel "34" 7]
def verhogingspercentage (ernstig : Bool) (eerdere : List EerdereOvertreding) (d : Dag) : Nat :=
  match eerdere.filter (·.telt d) with
  | [] => 0
  | [e] => if ernstig && e.ernstig then 200 else 100
  | _ => 200

/-- Art. 34 lid 3–7 en 10: de boete: het bedrag uit de beleidsregel met de verhoging. Leeskeuze: "onverminderd het derde en vierde lid" betekent dat het maximum ook na de verhoging geldt. -/
@[artikel "34" 1, artikel "34" 3, artikel "34" 4, artikel "34" 5, artikel "34" 6, artikel "34" 7, artikel "34" 10]
def boetebedrag (zwareOngevallen ernstig : Bool) (beleidsbedrag : Nat) (eerdere : List EerdereOvertreding) (d : Dag) : Nat :=
  min (maximumBoete zwareOngevallen) (beleidsbedrag + beleidsbedrag * verhogingspercentage ernstig eerdere d / 100)

/-- **De verhoging is nul, honderd of tweehonderd procent**: een boete wordt hoogstens drie keer zo hoog, en nooit hoger dan het maximum. -/
theorem boete_hoogstensDrieKeer (z e : Bool) (b : Nat) (l : List EerdereOvertreding) (d : Dag) : boetebedrag z e b l d ≤ 3 * b ∧ boetebedrag z e b l d ≤ maximumBoete z := by
  have h : verhogingspercentage e l d ≤ 200 := by unfold verhogingspercentage; split <;> (try split) <;> omega
  refine ⟨Nat.le_trans (Nat.min_le_right ..) ?_, Nat.min_le_left ..⟩
  have : b * verhogingspercentage e l d ≤ b * 200 := Nat.mul_le_mul_left b h
  omega

/-- **De tweede keer dubbel, de derde keer driedubbel.** Een boete van € 9.000 wordt € 18.000 en dan € 27.000. Is de fout ernstig, dan komt die derde trap al bij de tweede keer. -/
theorem boete_recidive : let d := Datum.nr ⟨2026, 9, 1⟩; let e (j : Nat) (x : Bool) : EerdereOvertreding := ⟨Datum.nr ⟨j, 9, 1⟩, true, true, x⟩
    boetebedrag false false 9000 [] d = 9000 ∧ boetebedrag false false 9000 [e 2024 false] d = 18000 ∧ boetebedrag false false 9000 [e 2022 false, e 2024 false] d = 27000 ∧
      boetebedrag false true 9000 [e 2024 true] d = 27000 := by decide +kernel

/-- **Een gewone fout wordt na vijf jaar vergeten, een ernstige na tien.** -/
theorem recidive_tijdvak : let d := Datum.nr ⟨2026, 9, 1⟩; let e (j t : Nat) (x : Bool) : EerdereOvertreding := ⟨Datum.nr ⟨j, 9, t⟩, true, true, x⟩
    (e 2021 1 false).telt d = true ∧ (e 2020 30 false).telt d = false ∧ (e 2020 30 true).telt d = true ∧ (e 2016 1 true).telt d = true ∧ (e 2015 30 true).telt d = false := by decide +kernel

/-- Zolang de eerste boete nog wordt aangevochten, telt zij niet mee. -/
theorem recidive_onherroepelijk (z e : Bool) (b : Nat) (g d : Dag) (s x : Bool) : boetebedrag z e b [⟨g, s, false, x⟩] d = min (maximumBoete z) b := by
  simp [boetebedrag, verhogingspercentage, EerdereOvertreding.telt]

/-- **Bij gevaarlijke stoffen is het maximum tien keer zo hoog**: € 1.100.000 tegen € 110.000. -/
theorem maximum_zwareOngevallen : maximumBoete true = 1100000 ∧ maximumBoete false = 110000 ∧ maximumBoete true = 10 * maximumBoete false := by decide

/-! ## Kosten en terugbetaling (art. 43 en 44) -/

/-- Art. 44: wat werknemers aan de naleving van deze wet meebetalen, in eurocent. Dat mag niets zijn. -/
@[artikel "44"]
def art44_inOrde (doorWerknemersBetaald : Nat) : Bool := doorWerknemersBetaald == 0

/-- **Veiligheidsschoenen zijn voor rekening van de baas**, maar op het doorberekenen staat geen boete: art. 44 ontbreekt in art. 33. -/
theorem art44_zonderBoete (n : Nat) : art44_inOrde (n + 1) = false ∧ beboetbaar nr!"44" = false := by refine ⟨by simp [art44_inOrde], by decide⟩

/-! ## Elke eis telt

Laat één eis weg, en de uitkomst verandert. Zo valt het op als een voorwaarde bij het overnemen van de tekst is vergeten. -/

/-- De bedrijfsarts, de andere deskundigen en de werknemers van een arbodienst begaan zelf een overtreding, elk bij hun eigen eis. -/
theorem overtreding_deskundigen (e : Bijstandseis) : overtredingDeskundigen.any (·.omvat nr!"14" (some 2) (some e.letter)) = (e.verantwoordelijke != .werkgever) ∧
    art33_lid1.any (·.omvat nr!"14" (some 2) (some e.letter)) = (e.verantwoordelijke == .werkgever) ∧ overtredingDeskundigen.any (·.omvat nr!"14a" (some 4) none) = true := by cases e <;> decide +kernel

/-- Regels uit een besluit zijn alleen beboetbaar als het besluit het zegt. -/
theorem besluitregel_aangewezen (a : Bool) : beboetbaar nr!"16" (some 10) none a = a ∧ beboetbaar nr!"16" (some 1) none a = false := by cases a <;> decide +kernel

/-- Een eerdere fout telt alleen als zij soortgelijk en onherroepelijk is, en van vóór deze. -/
theorem recidive_telt (s o x : Bool) (d : Dag) : (EerdereOvertreding.mk (Datum.nr ⟨2025, 1, 1⟩) s o x).telt (Datum.nr ⟨2026, 1, 1⟩) = (s && o) ∧ (EerdereOvertreding.mk d s o x).telt d = false := by
  refine ⟨by cases s <;> cases o <;> cases x <;> decide +kernel, ?_⟩
  simp [EerdereOvertreding.telt]

end Wetgeving.Arbeidsomstandighedenwet
