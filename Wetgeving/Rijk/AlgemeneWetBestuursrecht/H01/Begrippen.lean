import Basis.Verwijzing
import Basis.Tijd

/-!
# Algemene wet bestuursrecht

Bron: BWBR0005537, versie 1 januari 2024, geldend op 9 februari 2024.
https://puc.overheid.nl/mp-bundels/doc/PUC_33354_10/20240101/

De termijnberekeningen gebruiken dagnummers. Waar de Algemene termijnenwet een einddag
kan verschuiven, kan de aanroeper een kalendercorrectie meegeven.
-/

namespace Wetgeving.Awb

/-- Awb 1:2: iemand met zijn belangen, naar de drie gevallen van lid 1–3. `B` is het soort belang. -/
@[artikel "1:2"]
inductive Art1_2_Betrokkene (B : Type) where
  | persoon (eigen : B → Prop)
  /-- Lid 2: de belangen die het bestuursorgaan zijn toevertrouwd. -/
  | bestuursorgaan (toevertrouwd : B → Prop)
  /-- Lid 3: naast de eigen belangen de algemene en collectieve belangen die de rechtspersoon krachtens zijn
  doelstellingen én blijkens zijn feitelijke werkzaamheden in het bijzonder behartigt. -/
  | rechtspersoon (eigen algemeenOfCollectief krachtensDoelstelling blijkensWerkzaamheden : B → Prop)

/-- Awb 1:2 lid 2 en 3: wat als belang van de betrokkene telt. -/
@[artikel "1:2" 2, artikel "1:2" 3]
def Art1_2_Betrokkene.belang {B : Type} : Art1_2_Betrokkene B → B → Prop
  | .persoon eigen, b => eigen b
  | .bestuursorgaan toevertrouwd, b => toevertrouwd b
  | .rechtspersoon eigen algemeen doel werk, b => eigen b ∨ (algemeen b ∧ doel b ∧ werk b)

/-- Awb 1:2 lid 1: "degene wiens belang rechtstreeks bij een besluit is betrokken". Of een belang rechtstreeks
betrokken is, is een oordeel over het concrete besluit. -/
@[artikel "1:2" 1]
def art1_2_belanghebbende {B : Type} (w : Art1_2_Betrokkene B) (rechtstreeksBetrokken : B → Prop) : Prop :=
  ∃ b, w.belang b ∧ rechtstreeksBetrokken b

/-- Statuten alleen zijn niet genoeg: zonder feitelijke werkzaamheden en zonder eigen belang is een rechtspersoon geen
belanghebbende. -/
theorem art1_2_lid3_alleenStatuten {B : Type} (eigen algemeen doel werk rechtstreeks : B → Prop)
    (geenEigen : ∀ b, rechtstreeks b → ¬ eigen b) (geenWerk : ∀ b, rechtstreeks b → ¬ werk b) :
    ¬ art1_2_belanghebbende (.rechtspersoon eigen algemeen doel werk) rechtstreeks := by
  rintro ⟨b, h | h, r⟩
  · exact geenEigen b r h
  · exact geenWerk b r h.2.2

/-- Awb 1:3 lid 1 en 2: een beschikking is een besluit zonder algemene strekking,
waaronder de afwijzing van een aanvraag om zo'n besluit. -/
structure Besluitfeiten where
  doorBestuursorgaan : Prop
  schriftelijk : Prop
  publiekrechtelijkeRechtshandeling : Prop
  algemeneStrekking : Prop

/-- Awb 1:3 lid 1: de voorwaarden voor een besluit. -/
@[artikel "1:3"]
def art1_3_besluit (f : Besluitfeiten) : Prop :=
  f.doorBestuursorgaan ∧ f.schriftelijk ∧ f.publiekrechtelijkeRechtshandeling

/-- Awb 1:3 lid 2: een besluit zonder algemene strekking. -/
@[artikel "1:3"]
def art1_3_beschikking (f : Besluitfeiten) : Prop :=
  art1_3_besluit f ∧ ¬ f.algemeneStrekking

/-- Awb 1:3 lid 2, slot: "met inbegrip van de afwijzing van een aanvraag daarvan". `afgewezen` is het gevraagde
besluit, als `f` een aanvraag afwijst. Een schriftelijke afwijzing door een bestuursorgaan telt mee als het gevraagde
zelf een beschikking zou zijn. -/
@[artikel "1:3" 2]
def art1_3_lid2_beschikkingOfAfwijzing (f : Besluitfeiten) (afgewezen : Option Besluitfeiten) : Prop :=
  art1_3_beschikking f ∨ (f.doorBestuursorgaan ∧ f.schriftelijk ∧ ∃ g, afgewezen = some g ∧ art1_3_beschikking g)

/-- De afwijzing van een verzoek om een besluit van algemene strekking, zoals een verordening, is niet door het slot van
lid 2 een beschikking. -/
theorem art1_3_lid2_afwijzingAlgemeneStrekking (f g : Besluitfeiten) (hf : ¬ art1_3_beschikking f)
    (hg : g.algemeneStrekking) : ¬ art1_3_lid2_beschikkingOfAfwijzing f (some g) := by
  rintro (h | ⟨_, _, _, h, hb⟩)
  · exact hf h
  · cases h; exact hb.2 hg

/-- Awb 1:3 lid 3: de aanvrager is belanghebbende en verzoekt om een besluit. -/
@[artikel "1:3"]
def art1_3_aanvraag (belanghebbende verzoektOmBesluit : Prop) : Prop :=
  belanghebbende ∧ verzoektOmBesluit

/-- Awb 1:3 lid 4: een bij besluit vastgestelde algemene regel, geen algemeen verbindend
voorschrift, over de afweging van belangen, de vaststelling van feiten of de uitleg van
voorschriften bij het gebruik van een bevoegdheid. -/
@[artikel "1:3"]
def art1_3_beleidsregel (f : Besluitfeiten) (algemeneRegel algemeenVerbindendVoorschrift
    overGebruikVanBevoegdheid : Prop) : Prop :=
  art1_3_besluit f ∧ algemeneRegel ∧ ¬ algemeenVerbindendVoorschrift ∧ overGebruikVanBevoegdheid

end Wetgeving.Awb
