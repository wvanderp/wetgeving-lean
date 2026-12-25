import Basis.Verwijzing
import Wetgeving.Rijk.Vuurwerkbesluit.H01A.Registratienummer
import Wetgeving.Rijk.Vuurwerkbesluit.H02.Consumentenvuurwerk

/-!
# Vuurwerkbesluit, art. 2.1.3 en 1A.2.1 lid 3: wat er op consumentenvuurwerk moet staan

Bron: BWBR0013360, toestand 1 augustus 2026. <https://wetten.overheid.nl/BWBR0013360/2026-08-01>

Of een aanduiding zichtbaar en begrijpelijk is, of een gebruiksaanwijzing goed genoeg is, en of een afstand of "uitsluitend
buitenshuis" nodig is, zijn oordelen en dus invoer. Lid 5 (andere lidstaten) en lid 6 (doorvoer) zijn niet uitgewerkt.
-/

namespace Wetgeving.Vuurwerkbesluit

/-- Wat er op het vuurwerk staat, of op de kleinste verpakking als het vuurwerk klein is (art. 2.1.3 lid 3). -/
@[artikel "2.1.3"]
structure Etiket where
  /-- a: "Geschikt voor particulier gebruik". -/
  geschiktVoorParticulier : Bool
  /-- b: vermelding of afbeelding van het effect. -/
  effect : Bool
  /-- c: naam en postadres van de fabrikant. -/
  fabrikant : Bool
  /-- d: is de fabrikant in de EU gevestigd? Zo niet, dan ook de importeur. -/
  fabrikantInEU : Bool
  importeur : Bool := false
  /-- e: is er een importeur buiten Nederland, dan ook de distributeur. -/
  importeurBuitenNederland : Bool := false
  distributeur : Bool := false
  /-- f: naam en type, artikelnummer, registratienummers en partijnummer. -/
  naamEnArtikelnummer : Bool
  registratienummers : List Registratienummer
  partijnummer : Bool
  /-- g: de vermelde minimumleeftijd. -/
  minimumleeftijd : Option Nat
  /-- h: de vermelde categorie. -/
  categorie : Option Categorie
  /-- i: de netto explosieve massa in milligram. -/
  nemMilligram : Option Nat
  /-- j: gebruiksaanwijzing met waarschuwingen. -/
  gebruiksaanwijzing : Bool
  /-- Lid 2: "uitsluitend buitenshuis te gebruiken" en de minimale afstand in meters. -/
  uitsluitendBuitenshuis : Bool
  afstandMeter : Option Nat
  /-- Lid 4: in het Nederlands, zichtbaar, leesbaar, duidelijk, begrijpelijk en onuitwisbaar. -/
  nederlandsEnLeesbaar : Bool

/-- Art. 2.1.3 lid 1 onder f, g en h: de cijfers op het etiket kloppen met de categorie van het artikel. De leeftijd is die van
art. 2.3.5, en elk registratienummer is geldig en noemt dezelfde categorie. -/
@[artikel "2.1.3" 1]
def Etiket.kloptMet (e : Etiket) (c : Categorie) : Bool :=
  e.categorie == some c && e.minimumleeftijd == some (art2_3_5_minimumleeftijd c) &&
    !e.registratienummers.isEmpty && e.registratienummers.all fun r => r.geldig && r.categorie == c

/-- Art. 2.1.3 lid 2. F1: "in voorkomend geval" alleen buitenshuis, en een afstand. F2: altijd alleen buitenshuis, en
"in voorkomend geval" een afstand. `nodig` zegt of het voorkomende geval er is. We lezen "en een minimale
veiligheidsafstand" bij F1 als deel van het voorkomende geval. -/
@[artikel "2.1.3" 2]
def Etiket.lid2 (e : Etiket) (c : Categorie) (nodig : Bool) : Bool :=
  match c with
  | .f1 => !nodig || (e.uitsluitendBuitenshuis && e.afstandMeter.isSome)
  | _ => e.uitsluitendBuitenshuis && (!nodig || e.afstandMeter.isSome)

/-- **Art. 2.1.3 lid 1, 2 en 4**: het vuurwerk is voorzien van alles wat het artikel vraagt. -/
@[artikel "2.1.3"]
def art2_1_3_voorzien (e : Etiket) (c : Categorie) (nodig : Bool) : Bool :=
  e.geschiktVoorParticulier && e.effect && e.fabrikant && (e.fabrikantInEU || e.importeur) &&
    (!e.importeurBuitenNederland || e.distributeur) && e.naamEnArtikelnummer && e.partijnummer && e.kloptMet c &&
    e.nemMilligram.isSome && e.gebruiksaanwijzing && e.lid2 c nodig && e.nederlandsEnLeesbaar

/-- Art. 1A.2.1 lid 3: consumentenvuurwerk zonder de vereiste aanduidingen mag niemand hebben, leveren of gebruiken. -/
@[artikel "1A.2.1" 3]
def art1A_2_1_lid3_verboden (a : PyrotechnischArtikel) (e : Etiket) (nodig : Bool) : Bool :=
  art1_1_1_consumentenvuurwerk a && !art2_1_3_voorzien e a.categorie nodig

/-- Eén etiket past maar bij één categorie: een doos met "F1" en "12 jaar" voldoet niet voor vuurwerk van F2. -/
theorem Etiket.kloptMet_eenCategorie (e : Etiket) (c d : Categorie) (hc : e.kloptMet c = true)
    (hd : e.kloptMet d = true) : c = d := by
  simp only [Etiket.kloptMet, Bool.and_eq_true, beq_iff_eq] at hc hd
  exact Option.some.inj (hc.1.1.1.symm.trans hd.1.1.1)

end Wetgeving.Vuurwerkbesluit
