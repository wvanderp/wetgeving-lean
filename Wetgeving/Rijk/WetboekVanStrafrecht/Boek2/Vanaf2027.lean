import Basis.Looptijd
import Wetgeving.Rijk.WetboekVanStrafrecht.Boek2.PersoonEnVrijheid

/-!
# Wetboek van Strafrecht: artikelen die in 2027 ingaan (art. 273fa, 273fb, 273h, 273i en 285ba)

Bron: BWBR0001854, toestand 17 december 2026; de bron geeft deze artikelen de status "nog niet" met een datum.
<https://wetten.overheid.nl/BWBR0001854/2026-12-17>

* Art. 285ba, conversiehandelingen: vanaf 1 januari 2027 (Stb. 2026, 294).
* Art. 273fa, 273fb, 273h en 273i, ernstige benadeling en verzwaringen bij mensenhandel: vanaf 1 april 2027 (Stb. 2026, 312).

Art. 285ba geldt al en staat bij titel XVIII, in `PersoonEnVrijheid`. De andere vier staan hier, en niet in de lijst van geldende strafbepalingen (`titelXVIII`). Art. 273h noemt "kinderhandel" en "artikel 273f, tweede lid" als misdrijf;
in de tekst van nu bestaat dat niet en is lid 2 een begripsomschrijving. Art. 273f moet dus op 1 april 2027 mee veranderen. Die nieuwe tekst
staat nog niet in de bron. Lees dit bestand dan opnieuw.
-/

namespace Wetgeving.WetboekVanStrafrecht

/-- Vanaf welke dag het artikel geldt. -/
@[artikel "273fa", artikel "273fb", artikel "273h", artikel "273i", artikel "285ba"]
def inwerking2027 (a : Artikelnr) : Datum := if a == sr!"285ba" then ⟨2027, 1, 1⟩ else ⟨2027, 4, 1⟩

/-- De strafbepaling voor een feit van deze dag; vóór de ingangsdatum is het niet strafbaar (art. 1 lid 1). -/
@[artikel "1" 1]
def Strafbepaling.opFeitdag2027 (b : Strafbepaling) (feit : Datum) : Option Strafbepaling :=
  b.als (art1_lid1_strafbaar (decide ((inwerking2027 b.plaats.artikel).nr ≤ feit.nr)))

/-! ## Art. 273fa–273i: ernstige benadeling en mensenhandel -/

/-- Art. 273fa: ernstige benadeling. -/
@[artikel "273fa"]
def art273fa : Strafbepaling := strafbaar sr!"273fa" 0 (gevangenisOfBoete (jaar 6) .vijfde)
/-- Art. 273fa: arbeid laten verrichten onder voorwaarden of omstandigheden die iemand ernstig benadelen, door misleiding, misbruik van overwicht of
misbruik van een kwetsbare positie. -/
@[artikel "273fa"]
def art273fa_vervuld (middel : Option Uitbuitingsmiddel) (arbeid ernstigBenadeeld : Bool) : Bool :=
  middel.any [.misleiding, .misbruikVanOverwicht, .misbruikKwetsbarePositie].contains && arbeid && ernstigBenadeeld

/-- Art. 273fb: voordeel trekken uit mensenhandel, kinderhandel of ernstige benadeling. -/
@[artikel "273fb"]
def art273fb : Strafbepaling := strafbaar sr!"273fb" 0 (gevangenisOfBoete (jaar 6) .vijfde)
/-- Art. 273fb: opzettelijk voordeel, met kennis of ernstige reden voor een vermoeden van de herkomst. -/
@[artikel "273fb"]
def art273fb_vervuld (opzettelijkVoordeel weetOfErnstigVermoeden uitMensenhandelOfBenadeling : Bool) : Bool :=
  opzettelijkVoordeel && weetOfErnstigVermoeden && uitMensenhandelOfBenadeling

/-- De omstandigheden van art. 273h. -/
@[artikel "273h" 1, artikel "273h" 2, artikel "273h" 3, artikel "273h" 4, artikel "273h" 5]
structure Uitbuitingsverzwaring where
  /-- Lid 1: het gaat om prostitutie, andere seksuele handelingen of (behalve bij art. 273fa) organen. -/
  seksueelOfOrganen : Bool := false
  beroepOfGewoonte : Bool := false
  personen : Nat := 1
  ernstigeGeweldpleging : Bool := false
  misbruikBijzonderKwetsbarePositie : Bool := false
  leeftijd : Nat
  zwaarLetselOfLevensgevaar : Bool := false
  dood : Bool := false
  deriving DecidableEq, Repr

/-- Art. 273h lid 1 en 2: is er een grond om de straf met een derde te verhogen? -/
@[artikel "273h" 1, artikel "273h" 2]
def Uitbuitingsverzwaring.derde (v : Uitbuitingsverzwaring) (a : Artikelnr) : Bool :=
  (v.seksueelOfOrganen && srs!"273f, 273fa, 273fb".bevat a) ||
  ((v.beroepOfGewoonte || decide (2 ≤ v.personen) || v.ernstigeGeweldpleging || v.misbruikBijzonderKwetsbarePositie) &&
    srs!"273f t/m 273g".bevat a) ||
  (decide (v.leeftijd < 18) && srs!"273fa, 273fb, 273g".bevat a)

/-- Art. 273h: de straf na verzwaring; meer gronden tegelijk geven één derde (interpretatiekeuze, zoals bij art. 254). -/
@[artikel "273h" 3, artikel "273h" 4, artikel "273h" 5]
def Uitbuitingsverzwaring.toepassen (v : Uitbuitingsverzwaring) (b : Strafbepaling) : Strafbepaling :=
  let a := b.plaats.artikel
  if v.dood && srs!"273f, 273fa".bevat a then strafbaar sr!"273h" 5 levenslangOfBoete
  else if v.zwaarLetselOfLevensgevaar && a == sr!"273f" then strafbaar sr!"273h" 4 (gevangenisOfBoete (jaar 18) .vijfde)
  else if v.zwaarLetselOfLevensgevaar && a == sr!"273fa" then strafbaar sr!"273h" 3 (gevangenisOfBoete (jaar 9) .vijfde)
  else b.derdeHogerAls (v.derde a)

/-- Art. 273i: de bijkomende straffen bij art. 273f tot en met 273fb. -/
@[artikel "273i" 1, artikel "273i" 2]
def art273i_bijkomend (a : Artikelnr) (inBeroepBegaan : Bool) : Bijkomend :=
  if srs!"273f t/m 273fb".bevat a then art254a_straffen inBeroepBegaan else {}

/-- **Een uitbater die arbeidsmigranten misleidt en onderbetaalt, is straks strafbaar zonder dat uitbuiting bewezen wordt.** Op ernstige
benadeling staat de helft van de straf op mensenhandel. Met geweld als middel is het artikel juist niet vervuld; dan moet het mensenhandel zijn. -/
theorem art273fa_naast273f : art273fa_vervuld (some .misleiding) true true = true ∧
    art273fa_vervuld (some .dwangGeweldOfDreiging) true true = false ∧ 2 * art273fa.gevangenis = art273f_lid1.gevangenis := by decide

/-- **Wie van uitbuiting profiteert waarbij iemand sterft, krijgt daarvoor niet meer.** Dood en letsel tellen bij art. 273f en 273fa, niet bij het
voordeeltrekken. -/
theorem art273h_profiteur (l : Nat) (h : 18 ≤ l) :
    let v : Uitbuitingsverzwaring := { leeftijd := l, dood := true }
    v.toepassen art273fb = art273fb ∧ (v.toepassen art273fa).straf = levenslangOfBoete := by
  have : ¬ l < 18 := by omega
  constructor
  · simp [Uitbuitingsverzwaring.toepassen, Uitbuitingsverzwaring.derde, this, Strafbepaling.derdeHogerAls,
      show srs!"273f, 273fa".bevat art273fb.plaats.artikel = false by decide]
  · simp [Uitbuitingsverzwaring.toepassen, show srs!"273f, 273fa".bevat art273fa.plaats.artikel = true by decide, strafbaar]

/-- **De klant van een uitgebuite prostituee kan alles behouden wat de uitbuiter kan verliezen.** Art. 273i stopt vóór art. 273g. -/
theorem art273i_zonderKlant (b : Bool) : art273i_bijkomend sr!"273g" b = {} ∧ art273i_bijkomend sr!"273f" b = art273f_bijkomend b := by
  cases b <;> decide

/-! ## Vanaf welke dag -/

/-- De strafbepalingen die op 1 april 2027 gaan gelden. -/
def bepalingen2027 : List Strafbepaling := [art273fa, art273fb]

set_option maxRecDepth 8000 in
/-- **Conversiehandelingen zijn strafbaar vanaf 1 januari 2027, ernstige benadeling pas vanaf 1 april.** Voor een feit van een dag eerder kan niemand worden gestraft (art. 1 lid 1). De bepalingen van
1 april staan daarom nog niet in titel XVIII. -/
theorem bepalingen2027_ingang :
    [art285ba_lid1, art285ba_lid3, art285ba_lid4, art285ba_lid5].all (fun b => (b.opFeitdag2027 ⟨2026, 12, 31⟩).isNone && (b.opFeitdag2027 ⟨2027, 1, 1⟩).isSome) = true ∧
      bepalingen2027.all (fun b => (b.opFeitdag2027 ⟨2027, 3, 31⟩).isNone && (b.opFeitdag2027 ⟨2027, 4, 1⟩).isSome && !titelXVIII.contains b) = true := by decide

end Wetgeving.WetboekVanStrafrecht
