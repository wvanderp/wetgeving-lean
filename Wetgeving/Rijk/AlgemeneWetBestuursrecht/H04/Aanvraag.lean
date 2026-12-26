import Basis.Verwijzing
import Basis.Tijd

/-!
# Algemene wet bestuursrecht

Bron: BWBR0005537, toestand 2026-12-17.
<https://wetten.overheid.nl/BWBR0005537/2026-12-17>

De termijnberekeningen gebruiken dagnummers. Waar de Algemene termijnenwet een einddag
kan verschuiven, kan de aanroeper een kalendercorrectie meegeven.
-/

namespace Wetgeving.Awb

/-- Awb 4:5 leden 1–3: de gronden voor buitenbehandelingstelling. -/
@[artikel "4:5"]
inductive Art4_5_Grond where
  | wettelijkVereiste
  | geweigerdOpGrondVanArt2_15
  | onvoldoendeGegevens
  | noodzakelijkeVertaling
  | noodzakelijkeSamenvatting
  deriving DecidableEq, Repr

/-- Awb 4:5 leden 1–4: het dossier bevat een toepasselijke grond, de gelegenheid tot
aanvulling en de dag van aanvulling of van ongebruikt verstrijken van de hersteltermijn.
Dit predicaat geeft de bevoegdheid tot buitenbehandelingstelling binnen de termijn weer. Lid 5, zonder gelegenheid tot
herstel, staat in `H02/ElektronischVerkeer.lean`. -/
@[artikel "4:5"]
def art4_5_buitenbehandelingMogelijk (grondGeldt : Art4_5_Grond → Prop)
    (herstelGelegenheid : Prop) (eindeHerstel bekendgemaakt : Dag)
    (corrigeerEinddag : Dag → Dag := id) : Prop :=
  (∃ grond, grondGeldt grond) ∧ herstelGelegenheid ∧
    eindeHerstel ≤ bekendgemaakt ∧ bekendgemaakt ≤ corrigeerEinddag (eindeHerstel + weken 4)

/-! ## Art. 4:1–4:4: indiening en inhoud van de aanvraag -/

/-- Art. 4:1: de aanvraag is schriftelijk ingediend bij het bevoegde bestuursorgaan, tenzij een wettelijk voorschrift
anders bepaalt (`afwijkend`; dan telt of aan dat voorschrift is voldaan). -/
@[artikel "4:1"]
def art4_1_juistIngediend (schriftelijk bijBevoegdOrgaan : Bool) (afwijkend : Option Bool := none) : Bool :=
  afwijkend.getD (schriftelijk && bijBevoegdOrgaan)

/-- De aanvraag zelf (art. 4:2 lid 1). -/
@[artikel "4:2" 1]
structure Art4_2_Aanvraag where
  ondertekend : Bool
  /-- a -/
  naamEnAdres : Bool
  /-- b -/
  dagtekening : Bool
  /-- c: een aanduiding van de gevraagde beschikking. -/
  aanduidingBeschikking : Bool
  deriving DecidableEq, Repr

@[artikel "4:2" 1]
def Art4_2_Aanvraag.volledig (a : Art4_2_Aanvraag) : Bool :=
  a.ondertekend && a.naamEnAdres && a.dagtekening && a.aanduidingBeschikking

/-- Een gegeven of bescheid bij de aanvraag (art. 4:2 lid 2 en 4:3). -/
@[artikel "4:2" 2, artikel "4:3"]
structure Art4_2_Gegeven where
  /-- Nodig voor de beslissing op de aanvraag. -/
  nodig : Bool
  /-- De aanvrager kan er redelijkerwijs de beschikking over krijgen. -/
  verkrijgbaar : Bool
  verstrekt : Bool
  /-- Art. 4:3 lid 1: het belang van het gegeven weegt niet op tegen dat van de persoonlijke levenssfeer of van de
  bescherming van bedrijfs- en fabricagegegevens (oordeel). -/
  privacyOfBedrijfsbelangZwaarder : Bool := false
  /-- Art. 4:3 lid 2: een wettelijk voorschrift wijst het gegeven aan en bepaalt dat het moet worden overgelegd. -/
  verplichtOverTeLeggen : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:3: de aanvrager mag het gegeven weigeren. -/
@[artikel "4:3" 1, artikel "4:3" 2]
def Art4_2_Gegeven.magWeigeren (g : Art4_2_Gegeven) : Bool :=
  g.privacyOfBedrijfsbelangZwaarder && !g.verplichtOverTeLeggen

/-- Art. 4:2 lid 2 met 4:3: dit gegeven ontbreekt niet ten onrechte. -/
@[artikel "4:2" 2, artikel "4:3"]
def Art4_2_Gegeven.inOrde (g : Art4_2_Gegeven) : Bool :=
  g.verstrekt || !g.nodig || !g.verkrijgbaar || g.magWeigeren

/-- Art. 4:2: de aanvraag is volledig, met alle gegevens die de aanvrager moest geven. -/
@[artikel "4:2"]
def art4_2_voldaan (a : Art4_2_Aanvraag) (l : List Art4_2_Gegeven) : Bool := a.volledig && l.all (·.inOrde)

/-- Een aangewezen gegeven kan de aanvrager niet weigeren, hoe privé het ook is. -/
theorem art4_3_lid2_nietWeigeren (g : Art4_2_Gegeven) (h : g.verplichtOverTeLeggen = true) :
    g.magWeigeren = false := by simp [Art4_2_Gegeven.magWeigeren, h]

/-- Art. 4:4 lid 1: het bevoegde bestuursorgaan kan een formulier vaststellen als een wettelijk voorschrift dat niet al
regelt. -/
@[artikel "4:4" 1]
def art4_4_magFormulierVaststellen (bevoegdOpAanvraag wettelijkVoorzien : Bool) : Bool :=
  bevoegdOpAanvraag && !wettelijkVoorzien

/-- Een vraag op een aanvraagformulier (art. 4:4 lid 2). -/
@[artikel "4:4" 2]
structure Formuliervraag where
  /-- Het gevraagde gegeven is noodzakelijk voor de beschikking. -/
  noodzakelijk : Bool
  /-- Het formulier vermeldt dat antwoorden niet verplicht is. -/
  alsVrijwilligVermeld : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:4 lid 2: het formulier vraagt niet meer dan nodig, of zegt erbij dat antwoorden niet hoeft. -/
@[artikel "4:4" 2]
def art4_4_lid2_inOrde (vragen : List Formuliervraag) : Bool := vragen.all fun v => v.noodzakelijk || v.alsVrijwilligVermeld

/-- Eén overbodige vraag zonder die vermelding maakt het hele formulier onjuist. -/
theorem art4_4_lid2_overbodigeVraag (l : List Formuliervraag) (h : (⟨false, false⟩ : Formuliervraag) ∈ l) :
    art4_4_lid2_inOrde l = false := by
  unfold art4_4_lid2_inOrde
  rw [List.all_eq_false]
  exact ⟨_, h, by simp⟩

/-! ## Art. 4:6: de herhaalde aanvraag -/

/-- Art. 4:6 lid 2: het bestuursorgaan kan de nieuwe aanvraag afwijzen onder verwijzing naar de eerdere, zonder eerst
gelegenheid tot aanvulling te geven (art. 4:5). `eerderAfgewezen`: geheel of gedeeltelijk. -/
@[artikel "4:6" 1, artikel "4:6" 2]
def art4_6_vereenvoudigdAfwijzen (eerderAfgewezen nieuweFeitenVermeld : Bool) : Bool :=
  eerderAfgewezen && !nieuweFeitenVermeld

/-- Na een toewijzing geldt art. 4:6 niet: dan moet de nieuwe aanvraag gewoon worden beoordeeld. -/
theorem art4_6_nietNaToewijzing (n : Bool) : art4_6_vereenvoudigdAfwijzen false n = false := rfl

end Wetgeving.Awb
