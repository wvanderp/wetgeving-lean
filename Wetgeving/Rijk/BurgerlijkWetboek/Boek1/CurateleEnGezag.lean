import Basis.Verwijzing
import Basis.Tijd

/-!
# Burgerlijk Wetboek Boek 1: curatele en beëindiging van gezag

Bron: BWBR0002656, toestand 1 januari 2024 (`BWBR0002656_2024-01-01_0.xml`), geldend op de
peildatum 9 februari 2024. <https://wetten.overheid.nl/BWBR0002656/2024-02-09>
Voor "ontzetting" de laatste toestand van vóór 2015 (`BWBR0002656_2014-11-01_0.xml`).

APV 3:7 lid 1 onder a en b: de exploitant of beheerder "staat onder curatele" of "is ontzet uit
het ouderlijk gezag of de voogdij". Het geldende BW kent geen ontzetting meer, alleen
**beëindiging** van het gezag van een ouder (1:266) of van de voogdij (1:327). Zie
`ontzet_letterlijk` en `ontzet_ruim`.
-/

namespace Wetgeving.BurgerlijkWetboek

/-! ## Curatele (1:378, 1:381, 1:389) -/

/-- Art. 1:378 lid 1: de gronden. -/
@[artikel "1:378" 1]
inductive Art1_378_Grond where
  /-- Onder a: lichamelijke of geestelijke toestand. -/
  | toestand
  /-- Onder b: gewoonte van drank- of drugsmisbruik. -/
  | drankOfDrugs
  deriving DecidableEq, Repr

/-- Art. 1:378 lid 1: de kantonrechter kan onder curatele stellen. De drie voorwaarden zijn
oordelen van de rechter. -/
@[artikel "1:378" 1]
def art1_378_lid1_kan (grond : Option Art1_378_Grond)
    (belangenNietBehoorlijkOfVeiligheidInGevaar minderVerstrekkendeVoorzieningVolstaat : Bool) :
    Bool :=
  grond.isSome && belangenNietBehoorlijkOfVeiligheidInGevaar &&
    !minderVerstrekkendeVoorzieningVolstaat

/-- Een uitgesproken curatele. -/
structure Curatele where
  uitgesproken : Dag
  /-- Art. 1:378 lid 2: uitgesproken voor de meerderjarigheid; de dag van meerderjarigheid. -/
  meerderjarigOp : Option Dag := none
  /-- Art. 1:389 lid 1 onder a: de dag waarop de bepaalde tijdsduur is verstreken. -/
  tijdsduurTot : Option Dag := none
  /-- Art. 1:389 lid 1 onder c of lid 2: de dag waarop vervanging door bewind of mentorschap, of
  opheffing, werkt. -/
  vervangenOfOpgeheven : Option Dag := none
  deriving DecidableEq, Repr

/-- Art. 1:381 lid 1: de curatele werkt met ingang van de dag van de uitspraak, of van de
meerderjarigheid als zij eerder is uitgesproken. -/
@[artikel "1:381" 1]
def art1_381_lid1_werktVanaf (c : Curatele) : Dag :=
  match c.meerderjarigOp with
  | some d => max d c.uitgesproken
  | none => c.uitgesproken

/-- **Koppelpunt APV 3:7 lid 1 onder a** (en Alcoholwet art. 8 lid 1 onder c): de levende
persoon staat op dag `t` onder curatele (1:381 en 1:389). -/
@[artikel "1:381"]
def art1_381_onderCuratele (c : Curatele) (t : Dag) : Bool :=
  decide (art1_381_lid1_werktVanaf c ≤ t) &&
    c.tijdsduurTot.all (fun e => decide (t < e)) &&
    c.vervangenOfOpgeheven.all (fun e => decide (t < e))

def staatOnderCuratele (cs : List Curatele) (t : Dag) : Bool :=
  cs.any (art1_381_onderCuratele · t)

/-- Na opheffing staat niemand meer onder die curatele: APV 3:7 lid 1 onder a kijkt naar nu. -/
theorem art1_389_naOpheffing (c : Curatele) (e t : Dag) (h : c.vervangenOfOpgeheven = some e)
    (ht : e ≤ t) : art1_381_onderCuratele c t = false := by
  simp [art1_381_onderCuratele, h, Nat.not_lt.mpr ht]

/-! ## Gezag (1:245, 1:266, 1:327) -/

/-- Art. 1:245 lid 2 en 3: gezag is ouderlijk gezag (door een ouder) of voogdij (door een
ander). -/
@[artikel "1:245" 2]
inductive Gezag where
  | ouderlijkGezag
  | voogdij
  deriving DecidableEq, Repr

@[artikel "1:245" 3]
def art1_245_lid3_gezag (isOuder : Bool) : Gezag := if isOuder then .ouderlijkGezag else .voogdij

/-- De feiten voor de gronden van 1:266 lid 1 en 1:327. -/
structure Beeindigingsfeiten where
  /-- Onder a: de minderjarige wordt ernstig in zijn ontwikkeling bedreigd. -/
  ernstigBedreigd : Bool
  /-- Onder a: niet in staat de verantwoordelijkheid te dragen binnen een aanvaardbare termijn. -/
  nietInStaatBinnenTermijn : Bool
  /-- Onder b. -/
  gezagMisbruikt : Bool
  /-- 1:327 onder c: de vereiste beginseltoestemming (Wobka art. 2) ontbreekt. -/
  beginseltoestemmingOntbreekt : Bool := false
  deriving DecidableEq, Repr

/-- Art. 1:266 lid 1 (ouder) en 1:327 (voogd, natuurlijk persoon): de rechtbank kan beëindigen. -/
@[artikel "1:266", artikel "1:327"]
def art1_266_327_kanBeeindigen (g : Gezag) (f : Beeindigingsfeiten) : Bool :=
  (f.ernstigBedreigd && f.nietInStaatBinnenTermijn) || f.gezagMisbruikt ||
    (g == .voogdij && f.beginseltoestemmingOntbreekt)

/-- De rechterlijke maatregelen over gezag. -/
inductive Gezagsmaatregel where
  /-- 1:269 en 1:327 zoals die tot 2015 luidden. -/
  | ontzetting (g : Gezag)
  /-- 1:266 zoals dat tot 2015 luidde: ontheffing van een ongeschikte of onmachtige ouder. -/
  | ontheffing
  /-- 1:266 en 1:327, geldend recht. -/
  | beeindiging (g : Gezag)
  /-- 1:268 en 1:331: voorlopig; vervalt na drie maanden tenzij beëindiging is verzocht. -/
  | schorsing (g : Gezag)
  deriving DecidableEq, Repr

/-- Een maatregel over een persoon, met eventueel herstel in het gezag (1:277). -/
structure Gezagsbeslissing where
  maatregel : Gezagsmaatregel
  /-- De beslissing is van kracht. -/
  vanKracht : Bool := true
  /-- 1:277: de ouder is in het gezag hersteld. -/
  hersteld : Bool := false
  deriving DecidableEq, Repr

/-- **Koppelpunt APV 3:7 lid 1 onder b, letterlijke lezing**: alleen een ontzetting van vóór 2015.
Of een ontzetting na herstel nog telt, zegt de APV niet; wij lezen "is ontzet" als een nog
bestaande toestand. -/
def ontzet_letterlijk (bs : List Gezagsbeslissing) : Bool :=
  bs.any fun b => b.vanKracht && !b.hersteld &&
    match b.maatregel with | .ontzetting _ => true | _ => false

/-- **Koppelpunt APV 3:7 lid 1 onder b, ruime lezing**: ook beëindiging naar geldend recht. -/
def ontzet_ruim (bs : List Gezagsbeslissing) : Bool :=
  bs.any fun b => b.vanKracht && !b.hersteld &&
    match b.maatregel with | .ontzetting _ | .beeindiging _ => true | _ => false

theorem ontzet_letterlijk_dan_ruim (bs : List Gezagsbeslissing)
    (h : ontzet_letterlijk bs = true) : ontzet_ruim bs = true := by
  simp only [ontzet_letterlijk, ontzet_ruim, List.any_eq_true] at *
  obtain ⟨b, hb, h⟩ := h
  refine ⟨b, hb, ?_⟩
  cases hm : b.maatregel <;> simp_all

/-- Bij alleen maatregelen naar geldend recht is de letterlijke weigeringsgrond leeg. -/
theorem ontzet_letterlijk_leegNaarGeldendRecht (g : Gezag) :
    ontzet_letterlijk [⟨.beeindiging g, true, false⟩] = false ∧
    ontzet_ruim [⟨.beeindiging g, true, false⟩] = true := by cases g <;> decide

end Wetgeving.BurgerlijkWetboek
