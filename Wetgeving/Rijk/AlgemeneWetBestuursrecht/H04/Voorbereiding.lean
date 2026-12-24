import Basis.Verwijzing

/-!
# Awb, afdeling 4.1.2 (art. 4:7–4:12): horen bij de voorbereiding van een beschikking

Bron: BWBR0005537, toestand 2024-01-01_0, geldend op 9 februari 2024.
<https://wetten.overheid.nl/BWBR0005537/2024-02-09>

Art. 4:10 is vervallen.
-/

namespace Wetgeving.Awb

/-- De feiten voor art. 4:7: een aanvraag die geheel of gedeeltelijk wordt afgewezen. -/
@[artikel "4:7"]
structure Art4_7_Afwijzing where
  /-- Lid 1 onder a: de afwijzing steunt op gegevens over feiten en belangen die de aanvrager betreffen. -/
  steuntOpGegevensAanvrager : Bool
  /-- Lid 1 onder b: die wijken af van wat de aanvrager zelf heeft verstrekt. -/
  wijktAfVanEigenOpgave : Bool
  /-- Lid 2: de afwijking van de aanvraag kan slechts van geringe betekenis zijn. -/
  geringeBetekenis : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:7: de aanvrager moet vooraf zijn zienswijze kunnen geven. -/
@[artikel "4:7" 1, artikel "4:7" 2]
def art4_7_horen (f : Art4_7_Afwijzing) : Bool :=
  f.steuntOpGegevensAanvrager && f.wijktAfVanEigenOpgave && !f.geringeBetekenis

/-- De feiten voor art. 4:8: een beschikking die een ander raakt dan de aanvrager. -/
@[artikel "4:8"]
structure Art4_8_Belanghebbende where
  /-- Hij heeft de beschikking zelf aangevraagd. -/
  aanvrager : Bool := false
  /-- Hij heeft naar verwachting bedenkingen. -/
  bedenkingenVerwacht : Bool
  /-- Lid 1 onder a. -/
  steuntOpZijnGegevens : Bool
  /-- Lid 1 onder b: hij heeft die gegevens niet zelf verstrekt. -/
  nietZelfVerstrekt : Bool
  /-- Lid 2: hij heeft een wettelijke plicht om gegevens te verstrekken niet nageleefd. -/
  informatieplichtGeschonden : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:8: de belanghebbende moet vooraf zijn zienswijze kunnen geven. -/
@[artikel "4:8" 1, artikel "4:8" 2]
def art4_8_horen (b : Art4_8_Belanghebbende) : Bool :=
  !b.aanvrager && b.bedenkingenVerwacht && b.steuntOpZijnGegevens && b.nietZelfVerstrekt &&
    !b.informatieplichtGeschonden

/-- Een financiële beschikking, voor zover art. 4:12 haar onderscheidt. -/
@[artikel "4:12"]
structure Art4_12_Financieel where
  /-- Lid 1 onder a: bezwaar of administratief beroep staat open. -/
  bezwaarOfAdministratiefBeroep : Bool
  /-- Lid 1 onder b: de nadelige gevolgen kunnen daarna volledig ongedaan worden gemaakt. -/
  volledigHerstelbaar : Bool
  /-- Lid 2: weigering van een subsidie op grond van art. 4:35 of met art. 4:51, lagere vaststelling volgens art. 4:46
  lid 2, of intrekking of wijziging ten nadele van de ontvanger. -/
  subsidieUitzondering : Bool := false
  deriving DecidableEq, Repr

/-- Art. 4:11 en 4:12: gronden om niet te horen. -/
@[artikel "4:11", artikel "4:12"]
structure Art4_11_12_Gronden where
  /-- Art. 4:11 onder a. -/
  spoed : Bool := false
  /-- Art. 4:11 onder b: hij is al eerder gehoord en er zijn sindsdien geen nieuwe feiten. -/
  eerderGehoordGeenNieuweFeiten : Bool := false
  /-- Art. 4:11 onder c: het doel wordt alleen bereikt als hij niet vooraf van niets weet. -/
  doelVereistVerrassing : Bool := false
  /-- Art. 4:12: `none` als de beschikking geen financiële verplichting of aanspraak vaststelt. -/
  financieel : Option Art4_12_Financieel := none
  deriving DecidableEq, Repr

/-- Art. 4:12: afzien van horen mag bij een herstelbare financiële beschikking, maar niet bij de subsidiebesluiten van
lid 2. -/
@[artikel "4:12" 1, artikel "4:12" 2]
def Art4_12_Financieel.magAfzien (f : Art4_12_Financieel) : Bool :=
  f.bezwaarOfAdministratiefBeroep && f.volledigHerstelbaar && !f.subsidieUitzondering

/-- Art. 4:11 en 4:12 samen: het bestuursorgaan kan het horen achterwege laten. -/
@[artikel "4:11", artikel "4:12"]
def art4_11_12_magAfzien (g : Art4_11_12_Gronden) : Bool :=
  g.spoed || g.eerderGehoordGeenNieuweFeiten || g.doelVereistVerrassing || g.financieel.any (·.magAfzien)

/-- Hoe iemand is gehoord (art. 4:9). -/
@[artikel "4:9"]
inductive Art4_9_Gelegenheid where
  /-- Hij kon zelf kiezen tussen schriftelijk en mondeling. -/
  | naarKeuze
  | alleenSchriftelijk
  | alleenMondeling
  | geen
  deriving DecidableEq, Repr

/-- Afdeling 4.1.2: aan de hoorplicht is voldaan. Alleen een vrije keuze tussen schriftelijk en mondeling telt
(art. 4:9). `moetHoren` is de uitkomst van `art4_7_horen` of `art4_8_horen`. -/
@[artikel "4:7", artikel "4:8", artikel "4:9", artikel "4:11", artikel "4:12"]
def afdeling4_1_2_voldaan (moetHoren : Bool) (g : Art4_11_12_Gronden) (k : Art4_9_Gelegenheid) : Bool :=
  !moetHoren || art4_11_12_magAfzien g || k == .naarKeuze

/-- Alleen een brief laten schrijven is niet genoeg als de belanghebbende ook mondeling wil reageren. -/
theorem art4_9_alleenSchriftelijk : afdeling4_1_2_voldaan true {} .alleenSchriftelijk = false := rfl

/-- Bij een subsidiebesluit van art. 4:12 lid 2 helpt het niet dat bezwaar alles kan herstellen. -/
theorem art4_12_lid2_subsidie (k : Art4_9_Gelegenheid) (hk : k ≠ .naarKeuze) :
    afdeling4_1_2_voldaan true { financieel := some ⟨true, true, true⟩ } k = false := by
  cases k <;> first | exact absurd rfl hk | rfl

end Wetgeving.Awb
