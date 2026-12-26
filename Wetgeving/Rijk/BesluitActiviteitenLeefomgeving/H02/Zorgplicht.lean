import Basis.Verwijzing
import Wetgeving.Rijk.Omgevingswet.H01.Begrippen
import Wetgeving.Rijk.BesluitActiviteitenLeefomgeving.H03.MilieubelastendeActiviteiten

/-!
# Bal, hoofdstuk 2: oogmerken en specifieke zorgplicht

Bron: BWBR0041330, toestand van 18 december 2026. Art. 2.11 legt bij elke in hoofdstuk 3 aangewezen
milieubelastende activiteit een specifieke zorgplicht op met het oog op de belangen van art. 2.2.
Is een activiteit aangewezen, dan voorziet het Bal dus in de hinder die zij veroorzaakt, ook als
hoofdstuk 4 er geen regel over geeft. Koppelpunt voor APV 4:6 lid 3, 4:6a–4:6b lid 2, 4:13 lid 3 en
5:32 lid 3.
-/

namespace Wetgeving.BesluitActiviteitenLeefomgeving

/-- Art. 2.2 lid 1: oogmerken van de regels over milieubelastende activiteiten, voor zover van
belang voor de APV. -/
@[artikel "2.2" 1]
inductive Oogmerk where
  /-- Onder a. -/
  | veiligheid
  /-- Onder b. -/
  | gezondheid
  /-- Onder c 1° en 2°. -/
  | milieuverontreiniging
  /-- Onder c 4°. -/
  | afvalbeheer
  /-- Onder c 5°: geluid-, trilling-, licht- en geurhinder. -/
  | geluidhinder | trillinghinder | lichthinder | geurhinder
  /-- Het uiterlijk aanzien staat *niet* in art. 2.2. -/
  | uiterlijkAanzien
  deriving DecidableEq, Repr

/-- Art. 2.2 lid 1. -/
@[artikel "2.2" 1]
def art2_2_oogmerk : Oogmerk → Bool
  | .uiterlijkAanzien => false
  | _ => true

/-- Art. 2.11 lid 1: overtreding van de specifieke zorgplicht bij een aangewezen activiteit. -/
@[artikel "2.11" 1]
def art2_11_overtreding (mba : MbaFeiten) (z : Omgevingswet.Art1_7_Feiten) : Bool :=
  art2_1_aangewezen mba && !(Omgevingswet.art1_7_nageleefd { z with specifiekeRegels := false })

/-- Art. 2.1, 2.2 en 2.11: het Bal voorziet in de situatie, gezien het belang waarop de
APV-bepaling ziet. -/
@[artikel "2.11"]
def art2_11_voorziet (mba : MbaFeiten) (belang : Oogmerk) : Bool :=
  art2_1_aangewezen mba && art2_2_oogmerk belang

/-- APV 5:32 lid 3 noemt "afdeling 3.9 van het Besluit activiteiten leefomgeving" afzonderlijk. -/
def afd3_9_voorziet (mba : MbaFeiten) : Bool := afd3_9_aangewezen mba

/-- Voorziet afdeling 3.9, dan voorziet ook de Omgevingswet (via het Bal) voor geluidhinder: de
afzonderlijke vermelding in APV 5:32 lid 3 is overbodig. -/
theorem afd3_9_voorziet_dan_bal (mba : MbaFeiten) (h : afd3_9_voorziet mba = true) :
    art2_11_voorziet mba .geluidhinder = true := by
  have h' : afd3_9_aangewezen mba = true := h
  simp [art2_11_voorziet, art2_1_aangewezen, art2_2_oogmerk, h']

/-- Een geëxploiteerd crossterrein valt onder het Bal; iemand die incidenteel op een braakliggend
terrein crost niet. Voor hem blijft APV 5:32 gelden. -/
theorem art3_304_incidenteel_niet :
    afd3_9_voorziet { motorsport := some { exploiteertTerreinOfGebouw := true,
                                           sportenOfRecreerenGemotoriseerd := true } } = true ∧
    afd3_9_voorziet { motorsport := some { exploiteertTerreinOfGebouw := false,
                                           sportenOfRecreerenGemotoriseerd := true } } = false := by
  decide

/-- Een hond of enkele kippen: het Bal voorziet niet (het omgevingsplan soms
wel, zie `APVNissewaard2020.Samenloop.apv4_6a_voorziet`). Een veehouderij met 400
kippen: het Bal voorziet wel. -/
theorem art3_200_huisdier_niet :
    art2_11_voorziet { dieren := { kippen := 5 } } .geluidhinder = false ∧
    art2_11_voorziet { dieren := { kippen := 400 } } .geluidhinder = true := by decide

/-- Zo'n 30 m³ bedrijfsafval op een ander terrein opslaan is niet aangewezen: APV 4:13 geldt. -/
example : art2_11_voorziet { afvalopslag := some (.bedrijfsafval, false, true, 30) }
    .afvalbeheer = false := by decide

end Wetgeving.BesluitActiviteitenLeefomgeving
