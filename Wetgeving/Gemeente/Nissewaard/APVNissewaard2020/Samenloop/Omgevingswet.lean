import Wetgeving.Rijk.BesluitActiviteitenLeefomgeving.H06.Rijkswateren
import Wetgeving.Rijk.BesluitActiviteitenLeefomgeving.H08.Rijkswegen
import Wetgeving.Rijk.BesluitBouwwerkenLeefomgeving.H02.DrijvendeBouwwerken
import Wetgeving.Rijk.InvoeringsbesluitOmgevingswet.H07.Opslag

/-!
# "Voorzien bij of krachtens de Omgevingswet", per APV-artikel

De APV wijkt terug voor "situaties waarin wordt voorzien bij of krachtens de Omgevingswet". Dit
bestand telt de regels op die in dit project zijn uitgewerkt: het Bal, het Bbl en de rijksregels in
het omgevingsplan. Provincie en waterschap staan in hun eigen verordeningen; ook die berusten op de
wet (art. 2.5 en 2.6), maar de APV noemt ze afzonderlijk.

**De algemene zorgplicht (art. 1.6 en 1.7) telt niet mee.** Zij geldt voor iedereen en altijd; zou
zij "voorzien", dan had geen van deze APV-bepalingen nog betekenis. De wet zelf stelt haar in
art. 1.8 ook tegenover specifieke regels.

De parameter `kapstok` gaat over de zorgplichten van art. 22.18 en 22.20 van het omgevingsplan; zie
`InvoeringsbesluitOmgevingswet.bruidsschat_voorziet`. De APV vult hem overal met de vastgelegde keuze
`kapstokTelt` hieronder.
-/

namespace Wetgeving.APVNissewaard2020.Samenloop

open Wetgeving.Omgevingswet

open Wetgeving.BesluitActiviteitenLeefomgeving
open Wetgeving.InvoeringsbesluitOmgevingswet

/-- **Interpretatiekeuze**, voor de hele APV op deze ene plek vastgelegd: de zorgplichten van
art. 22.18 lid 2 en 22.20 lid 3 van het omgevingsplan tellen als "voorzien". Dat is de letterlijke
lezing: zij noemen overlast door geluid, trilling, dieren en verontreiniging met name. De andere
lezing (`false`): volgens de toelichting (Stb. 2020, 400) is het een "kapstokartikel" voor wat niet
elders is geregeld, en een vangnet zou dan voor de APV moeten wijken. Wie het verschil wil tonen,
geeft de predicaten hieronder `false` mee. -/
def kapstokTelt : Bool := true

/-- Welk oogmerk van art. 2.2 Bal bij de overlast hoort. Hinder door dieren is voor het Bal
geluidhinder of verontreiniging; hier geluidhinder. -/
def oogmerkVan : Overlast → Oogmerk
  | .geluid | .dieren => .geluidhinder
  | .trilling => .trillinghinder
  | .rookOfStank => .geurhinder
  | .verontreiniging => .milieuverontreiniging
  | .onzindelijk => .afvalbeheer
  | .licht => .lichthinder
  | .uiterlijkAanzien => .uiterlijkAanzien

/-- Voorzien in deze overlast: door het Bal (aangewezen activiteit) of door het omgevingsplan. -/
def overlast_voorziet (kapstok : Bool) (a : Activiteitfeiten) (o : Overlast) : Bool :=
  art2_11_voorziet a.mba (oogmerkVan o) || bruidsschat_voorziet kapstok a o

/-- APV 4:6 lid 3: overige geluidhinder. -/
def apv4_6_voorziet (kapstok : Bool) (a : Activiteitfeiten) : Bool :=
  overlast_voorziet kapstok a .geluid

/-- APV 4:6a lid 2: (geluid)hinder door dieren. -/
def apv4_6a_voorziet (kapstok : Bool) (a : Activiteitfeiten) : Bool :=
  overlast_voorziet kapstok a .dieren

/-- APV 4:6b lid 2: (geluid)hinder door motorvoertuigen en bromfietsen. -/
def apv4_6b_voorziet (kapstok : Bool) (a : Activiteitfeiten) : Bool :=
  overlast_voorziet kapstok a .geluid

/-- APV 4:13 lid 3: opslag. Voorzien door het Bal (aangewezen afvalopslag), door de regels voor mest
en kuilvoer, of door de zorgplichten als de opslag overlast geeft. -/
def apv4_13_voorziet (kapstok : Bool) (a : Activiteitfeiten) (o : Option Agrarischeopslag)
    (overlast : List Overlast) : Bool :=
  art2_11_voorziet a.mba .afvalbeheer ||
    o.any (fun x => art22_240_art22_246_regelt a x) ||
    overlast.any (overlast_voorziet kapstok a)

/-- APV 2:14 lid 3: winkelwagentjes. Art. 22.53 van het omgevingsplan verplicht de winkel om van haar
afkomstige materialen binnen 25 m te verwijderen; een winkelwagentje is hier als zo'n materiaal
gelezen. Daarbuiten blijft de APV gelden. -/
def apv2_14_voorziet (winkel : Activiteitfeiten) (afstandM : Nat) : Bool :=
  art22_53_regelt winkel afstandM

/-- APV 5:32 lid 3: "voorzien door de Omgevingswet, afdeling 3.9 Bal". -/
def apv5_32_voorziet (kapstok : Bool) (a : Activiteitfeiten) : Bool :=
  afd3_9_voorziet a.mba || overlast_voorziet kapstok a .geluid

/-- APV 2:10 lid 6, 2:11 lid 3, 2:12 lid 3, 2:46 lid 2, 2:64 lid 4, 5:20 lid 1, 5:24 lid 4, 5:25 lid 3 en
5:30 lid 2: er zijn rijksregels voor de beperkingengebiedactiviteit bij een rijksweg of een
waterstaatswerk van het Rijk. -/
def beperkingengebied_rijksregels (weg : Option Art8_1_Feiten) (water : Option Art6_1_Feiten) : Bool :=
  weg.any art8_1_regelsGesteld || water.any art6_1_regelsGesteld

/-- APV 5:25 lid 3: het Bbl (het vaartuig is een bouwwerk) of regels bij een rijkswater. -/
def apv5_25_voorziet (o : BesluitBouwwerkenLeefomgeving.DrijvendObject)
    (water : Option Art6_1_Feiten) : Bool :=
  BesluitBouwwerkenLeefomgeving.vaartuig_voorziet o || beperkingengebied_rijksregels none water

/-- Muziek op straat of een blaffende hond op het trottoir: de Omgevingswet voorziet er niet in,
hoe men de kapstok ook leest. De APV geldt. -/
theorem overlast_op_straat_niet_voorzien (k : Bool) (o : Overlast) (aard : Aard) :
    overlast_voorziet k { aard := aard, plaats := .openbareBuitenruimte } o = false := by
  have h := bruidsschat_openbare_ruimte k
    { aard := aard, plaats := .openbareBuitenruimte } o rfl
  have h2 : art2_11_voorziet {} (oogmerkVan o) = false := by cases o <;> decide
  simp only [overlast_voorziet, h, h2, Bool.or_false]

/-- Muziek of een blaffende hond in de tuin: hier hangt de APV af van de lezing. Telt de
kapstok, dan wijken 4:6 en 4:6a voor het omgevingsplan. -/
theorem overlast_in_tuin_hangt_af_van_lezing :
    let tuin : Activiteitfeiten := { aard := .wonen, plaats := .openErfOfTerrein }
    apv4_6_voorziet true tuin = true ∧ apv4_6_voorziet false tuin = false ∧
    apv4_6a_voorziet true tuin = true ∧ apv4_6a_voorziet false tuin = false := by decide

/-- Gevolg van de keuze `kapstokTelt`: de APV-artikelen over geluid en dieren gelden niet voor
hinder vanaf een erf of terrein of vanuit een bouwwerk, wat die hinder ook veroorzaakt. -/
theorem kapstokTelt_erf_en_bouwwerk (a : Activiteitfeiten)
    (h : a.plaats = .openErfOfTerrein ∨ a.plaats = .bouwwerk) :
    apv4_6_voorziet kapstokTelt a = true ∧ apv4_6a_voorziet kapstokTelt a = true := by
  rcases h with h | h <;>
    simp [apv4_6_voorziet, apv4_6a_voorziet, overlast_voorziet, bruidsschat_voorziet, kapstokTelt,
      art22_18_regelt, art22_20_regelt, h]

/-- Alleen het uiterlijk aanzien: daarvoor stelt geen van deze regels iets. APV 4:13 behoudt dat
belang dus volledig, tenzij de opslag zelf (mest, kuilvoer, afval) is geregeld. -/
theorem apv4_13_uiterlijk_aanzien (k : Bool) (a : Activiteitfeiten) :
    overlast_voorziet k a .uiterlijkAanzien = false := by
  simp [overlast_voorziet, oogmerkVan, art2_11_voorziet, art2_2_oogmerk, bruidsschat_voorziet,
    art22_44_regelt, art22_42_oogmerk, art22_18_regelt, art22_20_regelt]

/-- Bij een winkel: een wagentje op 20 m valt onder het omgevingsplan, op 60 m onder APV 2:14. -/
theorem apv2_14_afstand :
    let winkel : Activiteitfeiten := { plaats := .bouwwerk, milieubelastend := true }
    apv2_14_voorziet winkel 20 = true ∧ apv2_14_voorziet winkel 60 = false := by decide

end Wetgeving.APVNissewaard2020.Samenloop
