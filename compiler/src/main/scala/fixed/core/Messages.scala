package fixed.core

import fixed.util.Span

sealed trait MessagePart

final case class MessageText(text: String) extends MessagePart

final case class FieldStep(index: Int, container: Type, fieldType: Type)

final case class MessageValue(name: String, baseType: Type, steps: List[FieldStep], tpe: Type, span: Span)
    extends MessagePart
