import Wetgeving.Rijk.Vreemdelingenwet2000.H03.Verblijf

/-!
# Vreemdelingenbesluit 2000, art. 4.21: met welk document een vreemdeling zich legitimeert

Bron: BWBR0011825, toestand 17 december 2026. <https://wetten.overheid.nl/BWBR0011825/2026-12-17>

Dit zijn de documenten van art. 50 lid 1 van de Vreemdelingenwet 2000. Art. 1 lid 1 onder 2° van de Wet op de identificatieplicht wijst ze ook buiten het vreemdelingentoezicht aan als identiteitsbewijs.
-/

namespace Wetgeving.Vreemdelingenbesluit2000

open Vreemdelingenwet2000 (Grond Verblijf)

/-- De soorten documenten van art. 4.21 lid 1. -/
@[artikel "4.21" 1]
inductive Identiteitsdocument where
  /-- a, en b onder 4°: een Nederlands verblijfsdocument. -/
  | verblijfsdocument
  /-- b, aanhef: een geldig nationaal paspoort of geldige identiteitskaart van een burger van de Unie, de EER of Zwitserland. -/
  | paspoortOfKaartUnie
  /-- b onder 1°–3°: een geldig nationaal paspoort met visum, inreisstempel of verklaring, in de eerste maanden van een familielid. -/
  | paspoortFamilielid
  /-- c: het document voor asielzoekers. -/
  | asielzoekersdocument
  /-- d: een vervangend document voor wie geen geldig document voor grensoverschrijding heeft. -/
  | vervangendDocument
  /-- e: een geldig document voor grensoverschrijding. -/
  | grensdocument
  deriving DecidableEq, Repr

/-- De feiten waarvan het document verder afhangt. -/
@[artikel "4.21" 1]
structure Documentfeiten where
  /-- c: er loopt een asielaanvraag. -/
  asielaanvraag : Bool := false
  /-- b: zelf de nationaliteit van een lidstaat, EER-staat of Zwitserland. -/
  zelfOnderdaan : Bool := false
  /-- b onder 1°–3°: de eerste periode is voorbij en er is een verblijfsdocument. -/
  familielidMetVerblijfsdocument : Bool := false
  /-- d: beschikt over een geldig document voor grensoverschrijding. -/
  geldigGrensdocument : Bool := true
  deriving DecidableEq, Repr

/-- Art. 4.21 lid 1: welk document bij de grond van het verblijf hoort. `none`: geen rechtmatig verblijf. -/
@[artikel "4.21" 1]
def art4_21_document (g : Option Grond) (f : Documentfeiten) : Identiteitsdocument :=
  match g with
  | some .a | some .b | some .c | some .d => .verblijfsdocument
  | some .e => if f.zelfOnderdaan then .paspoortOfKaartUnie else if f.familielidMetVerblijfsdocument then .verblijfsdocument else .paspoortFamilielid
  | some .m => .asielzoekersdocument
  | some .f | some .g | some .h | some .j | some .k =>
    if f.asielaanvraag then .asielzoekersdocument else if f.geldigGrensdocument then .grensdocument else .vervangendDocument
  | _ => .grensdocument

/-- Art. 4.21 lid 2: de documenten onder c en d krijgt een kind onder de twaalf alleen als het er een redelijk belang bij heeft. -/
@[artikel "4.21" 2]
def art4_21_lid2_wordtVerstrekt (d : Identiteitsdocument) (geboren op : Datum) (redelijkBelang : Bool) : Bool :=
  !(d == .asielzoekersdocument || d == .vervangendDocument) || geboren.leeftijdBereikt op 12 || redelijkBelang

/-- Een asielzoeker hoeft geen paspoort te tonen, ook niet als hij er een heeft. -/
theorem art4_21_asielzoeker (d : Dag) (p : Bool) :
    art4_21_document (Vreemdelingenwet2000.art8_gronden { status := .andere, procedure := some (.asielaanvraag {}) } d).head?
      { asielaanvraag := true, geldigGrensdocument := p } = .asielzoekersdocument := rfl

/-- **Wie hier niet mag zijn, moet zich legitimeren met een document dat hij vaak niet heeft**: een geldig document voor grensoverschrijding. Een vervangend document is er alleen bij rechtmatig verblijf. -/
theorem art4_21_zonderVerblijf (f : Documentfeiten) : art4_21_document none f = .grensdocument := rfl

end Wetgeving.Vreemdelingenbesluit2000
