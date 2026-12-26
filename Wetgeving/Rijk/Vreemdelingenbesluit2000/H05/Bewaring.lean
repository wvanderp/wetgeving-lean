import Wetgeving.Rijk.Vreemdelingenwet2000.H07.Bewaring

/-!
# Vreemdelingenbesluit 2000, art. 5.8, 5.9 lid 3, 5.11 lid 4 en 5.15: waarborgen bij bewaring

Bron: BWBR0011825, toestand 17 december 2026 (Stb. 2026, 128). <https://wetten.overheid.nl/BWBR0011825/2026-12-17>
-/

namespace Wetgeving.Vreemdelingenbesluit2000

open Vreemdelingenwet2000 (Vrijheidsmaatregel)

/-- Art. 5.8 lid 1: het gehoor vooraf geldt bij art. 59, 59a en 59b van de wet, dus niet bij ophouden aan de grens. -/
@[artikel "5.8" 1]
def art5_8_gehoorNodig (m : Vrijheidsmaatregel) : Bool := m == .uitzetting || m == .overdracht || m == .asielzoeker

/-- Hoe het gehoor verliep. -/
@[artikel "5.8"]
structure Gehoor where
  vooraf : Bool
  /-- Lid 2: het gehoor vooraf kon niet worden afgewacht (oordeel). -/
  konNietWachten : Bool := false
  /-- Lid 2: dan is hij zo spoedig mogelijk daarna gehoord. -/
  spoedigDaarna : Bool := false
  /-- Lid 3. -/
  procesVerbaal : Bool := true
  /-- Lid 4: op tijd verteld dat een raadsman erbij mag zijn. -/
  opRaadsmanGewezen : Bool := true
  deriving DecidableEq, Repr

/-- Art. 5.8 lid 1–4: het gehoor voldoet. -/
@[artikel "5.8" 1, artikel "5.8" 2, artikel "5.8" 3, artikel "5.8" 4]
def art5_8_inOrde (m : Vrijheidsmaatregel) (g : Gehoor) : Bool :=
  !art5_8_gehoorNodig m || ((g.vooraf || (g.konNietWachten && g.spoedigDaarna)) && g.procesVerbaal && g.opRaadsmanGewezen)

/-- Haast maakt een gehoor achteraf mogelijk, maar neemt het niet weg. -/
theorem art5_8_haast (m : Vrijheidsmaatregel) (h : art5_8_gehoorNodig m = true) :
    art5_8_inOrde m { vooraf := false, konNietWachten := true, spoedigDaarna := true } = true ∧
    art5_8_inOrde m { vooraf := false, konNietWachten := true } = false ∧ art5_8_inOrde m { vooraf := false, spoedigDaarna := true } = false := by
  simp [art5_8_inOrde, h]

/-- **Wie de wet laat vrijgaan als de rechter te laat is, moet vooraf worden gehoord als hij in een cel komt; aan de grens hoeft dat niet.** De twee waarborgen lopen dus niet gelijk. -/
theorem art5_8_anderDanArt94 :
    Vrijheidsmaatregel.grensAsiel.vervaltBijUitblijven = true ∧ art5_8_gehoorNodig .grensAsiel = false ∧
    Vrijheidsmaatregel.uitzetting.vervaltBijUitblijven = false ∧ art5_8_gehoorNodig .uitzetting = true := by decide

/-- Art. 5.9 lid 3 en 5, 5.11 lid 4: de vreemdeling moet eruit als er geen grond meer is, of als het vastzitten zijn gezondheid ernstig in gevaar zou brengen en hij bijzondere opvangbehoeften heeft. -/
@[artikel "5.9" 3, artikel "5.9" 5, artikel "5.11" 4]
def moetVrij (grondAanwezig bijzondereBehoeften gezondheidErnstigInGevaar : Bool) : Bool :=
  !grondAanwezig || (bijzondereBehoeften && gezondheidErnstigInGevaar)

/-- Ook met een geldige grond kan het vastzitten niet doorgaan als iemand er ernstig ziek van wordt. -/
theorem moetVrij_gezondheid (g : Bool) : moetVrij g true true = true := by cases g <;> rfl

/-- Art. 5.15 lid 1–3: een kind zonder begeleiding zit alleen vast als laatste middel, zo kort mogelijk, gescheiden van volwassenen en niet in een justitiële jeugdinrichting. -/
@[artikel "5.15" 1, artikel "5.15" 2, artikel "5.15" 3]
def art5_15_inOrde (laatsteMiddel zoKortMogelijk gescheidenVanVolwassenen jeugdinrichting : Bool) : Bool :=
  laatsteMiddel && zoKortMogelijk && gescheidenVanVolwassenen && !jeugdinrichting

/-- Een jeugdinrichting is nooit goed, hoe kort het ook duurt. -/
theorem art5_15_jeugdinrichting (a b c : Bool) : art5_15_inOrde a b c true = false := by simp [art5_15_inOrde]

end Wetgeving.Vreemdelingenbesluit2000
